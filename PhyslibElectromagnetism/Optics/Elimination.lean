/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Medium
public import PhyslibElectromagnetism.Optics.Microscopic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trajectory error for fast polarisation elimination

Use the real resonant two-level model of Medium, with constant pump and
loss rates in inverse seconds. The comparison is between *solutions* on
[0,T], in the sup norm on dimensionless inversion and intensity. It uses
the Grönwall approach of QMKitChecks.Sturm, with an extra decaying budget
for the initial layer. We do not assume an initially equilibrated dipole.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Laser
open Set Filter
open scoped Topology

/-- Class-B vector field with inverse population and photon lifetimes a
and b, pump r, and state (normalised inversion, normalised intensity). -/
def rates (a b r : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (a*(r-X.1-X.1*X.2), b*((X.1-1)*X.2))

/-- Lipschitz estimate on the box of radius R. Only the full inversion
and the comparison intensity need to be bounded in this order. -/
theorem rates_bound (a b r : ℝ) (X Y : ℝ × ℝ) {R : ℝ}
    (hx : |X.1| ≤ R) (hy : |Y.2| ≤ R) :
    ‖rates a b r X - rates a b r Y‖ ≤ (|a|+|b|)*(1+2*R)*‖X-Y‖ := by
  have hr := (abs_nonneg _).trans hx
  have dx : |X.1-Y.1| ≤ ‖X-Y‖ := norm_fst_le (X-Y)
  have dy : |X.2-Y.2| ≤ ‖X-Y‖ := norm_snd_le (X-Y)
  have dp : |X.1*X.2-Y.1*Y.2| ≤ 2*R*‖X-Y‖ := by
    rw [show X.1*X.2-Y.1*Y.2 = X.1*(X.2-Y.2)+(X.1-Y.1)*Y.2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, mul_comm |X.1-Y.1|, show 2*R*‖X-Y‖ = R*‖X-Y‖+R*‖X-Y‖ by ring]
    gcongr
  rw [norm_prod_le_iff, mul_assoc]
  simp only [rates, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, ← mul_sub]
  constructor
  · rw [abs_mul, show r-X.1-X.1*X.2-(r-Y.1-Y.1*Y.2) =
        -((X.1-Y.1)+(X.1*X.2-Y.1*Y.2)) by ring, abs_neg]
    apply mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) _ (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  · rw [abs_mul, show (X.1-1)*X.2-(Y.1-1)*Y.2 =
        (X.1*X.2-Y.1*Y.2)-(X.2-Y.2) by ring]
    apply mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) _ (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (by linarith)

-- Add the unspent integral of the forcing to the distance before applying
-- Grönwall. A sup bound on the forcing alone loses a factor Γ at t = 0.
private theorem budget {f v : ℝ → ℝ × ℝ} {B e : ℝ → ℝ} {K T : ℝ}
    (hk : 0 ≤ K)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t)
    (db : ∀ t ∈ Icc 0 T, HasDerivAt B (-(e t)) t)
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (bound : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ K*‖f t‖ + e t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ (‖f 0‖ + B 0)*Real.exp (K*T) := by
  let F x := ‖f x‖ + B x
  have cont : ContinuousOn F (Icc 0 T) :=
    fun x hx => ((df x hx).continuousAt.norm.add (db x hx).continuousAt).continuousWithinAt
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun x => ‖v x‖ - e x) (K := K) (ε := 0) cont
    (by
      intro x hx s hs
      have hx' := Ico_subset_Icc_self hx
      obtain ⟨m, hm, hm'⟩ := exists_between hs
      have d := (hasDerivAt_iff_tendsto_slope_left_right.mp (db x hx')).2
      have u := ((df x hx').hasDerivWithinAt (s := Ici x)).liminf_right_slope_norm_le
        (show ‖v x‖ < m + e x by linarith)
      refine u.mp ((d.eventually (gt_mem_nhds (show -e x < s-(m+e x) by linarith))).mono ?_)
      intro z hz hu
      rw [slope_def_field, div_eq_inv_mul] at hz
      dsimp [F]
      linarith)
    (le_refl (F 0))
    (by
      intro x hx
      have h := Ico_subset_Icc_self hx
      dsimp [F]
      linarith only [bound x h, mul_nonneg hk (hb x h)])
    t ht
  rw [sub_zero, gronwallBound_ε0] at h
  have h0 := hb 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  apply (le_add_of_nonneg_right (hb t ht) : ‖f t‖ ≤ F t).trans
  apply h.trans
  dsimp [F]
  gcongr
  exact ht.2

/-- Integrated adiabatic elimination estimate. P' = F − ΓP is the fast
variable. A residual q P'/Γ enters the population and photon equations
with opposite signs before scaling by a and b. Assume |q| ≤ C and
|F'| ≤ M. The initial mismatch contributes its area, so a bounded
initial polarisation with bounded drive costs at most order 1/Γ on
fixed intervals with uniform slow constants. -/
theorem elimination {P F dF q : ℝ → ℝ} {X Y : ℝ → ℝ × ℝ} {Γ a b r R C M T : ℝ}
    (hg : 0 < Γ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt P (F t - Γ*P t) t)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt F (dF t) t)
    (hv : ∀ t ∈ Icc 0 T, |dF t| ≤ M)
    (hq : ∀ t ∈ Icc 0 T, |q t| ≤ C)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt X (rates a b r (X t) +
      (a*(q t*(F t-Γ*P t)/Γ), -b*(q t*(F t-Γ*P t)/Γ))) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt Y (rates a b r (Y t)) t)
    (box : ∀ t ∈ Icc 0 T, |(X t).1| ≤ R ∧ |(Y t).2| ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖X t - Y t‖ ≤ (‖X 0 - Y 0‖ + (|a|+|b|)*C*(M*T + |F 0-Γ*P 0|)/Γ^2) *
      Real.exp ((|a|+|b|)*(1+2*R)*T) := by
  let A := |a|+|b|
  let r₀ := |F 0 - Γ*P 0|
  let w x := Real.exp (-(Γ*x))
  let B x := A*C*(M*(T-x) + r₀*w x)/Γ^2
  let e x := A*(C*(M/Γ+r₀*w x)/Γ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hR := (abs_nonneg _).trans (box _ ht).1
  have h₀ : 0 ≤ r₀ := abs_nonneg _
  have dB (x : ℝ) (_ : x ∈ Icc 0 T) : HasDerivAt B (-(e x)) x := by
    have dx := hasDerivAt_id' x
    have dw := ((dx.const_mul Γ).neg.exp).const_mul r₀
    convert ((((dx.const_sub T).const_mul M).add dw).const_mul (A*C)).div_const (Γ^2) using 1
    unfold e w
    simp only [Pi.neg_apply]
    field_simp
    ring
  have pos (x : ℝ) (h : x ∈ Icc 0 T) : 0 ≤ B x := by
    have := sub_nonneg.mpr h.2
    unfold B w
    positivity
  have hB : B 0 = A*C*(M*T+r₀)/Γ^2 := by simp [B,w]
  rw [← hB]
  refine budget (K := A*(1+2*R)) (by positivity) (fun x h => (hx x h).sub (hy x h))
    dB pos ?_ ht
  intro x h
  have sub : Icc 0 x ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right h.2
  have dp : |F x - Γ*P x| ≤ M/Γ + r₀*w x := by
    apply (tracking P F dF Γ M x hg h.1 (fun y hy => hp y (sub hy))
      (fun y hy => hf y (sub hy)) (fun y hy => hv y (sub hy))).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) (Real.exp_pos _).le)
  let s := q x*(F x-Γ*P x)/Γ
  have ds : |s| ≤ C*(M/Γ + r₀*w x)/Γ := by
    unfold s
    rw [abs_div, abs_of_pos hg, abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul (hq x h) dp (abs_nonneg _) hc) hg.le
  have err : ‖(a*s, -b*s)‖ ≤ e x := by
    simp only [Prod.norm_mk, Real.norm_eq_abs, abs_mul, abs_neg, max_le_iff]
    exact ⟨mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) ds (abs_nonneg _) hA,
      mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) ds (abs_nonneg _) hA⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (rates_bound a b r _ _ (box x h).1 (box x h).2) err)

/-- Pointwise cavity equation and matrix master equation on the resonant
meridian. Derivatives use physical time. The stationary data of
`bright_example` give a nonzero constant solution. -/
def coupled (u d h g k l : ℝ) (E D P : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt E (k*P t-l*E t) t ∧
  ∃ v w, HasDerivAt D v t ∧ HasDerivAt P w t ∧
    (!![v/2,w/2;w/2,-v/2] : Matrix (Fin 2) (Fin 2) ℝ) =
      generator (g*E t) u d h (state (D t) (P t))

/-- The actual drive derivative and the two slow derivatives, with their
shared residual, follow from the coupled equations before any estimate. -/
theorem coupled.derivatives {u d h g k l t : ℝ} {E D P : ℝ → ℝ}
    (sol : coupled u d h g k l E D P t) (ha : 0 < u+d) (hh : 0 ≤ h) (hl : 0 < l) :
    let Γ := (u+d)/2+h
    let A := 1/(u+d)
    let B := g*k/(Γ*l)
    let J := A*g^2/Γ
    let F z := g*E z*D z
    let X z := (B*D z, J*E z^2)
    let e := A*B*g*E t*(F t-Γ*P t)/Γ
    HasDerivAt D (u-d-(u+d)*D t-g*E t*P t) t ∧
    HasDerivAt P (F t-Γ*P t) t ∧
    HasDerivAt F (g*(k*P t-l*E t)*D t+g*E t*(u-d-(u+d)*D t-g*E t*P t)) t ∧
    HasDerivAt X (rates (u+d) (2*l) (A*B*(u-d)) (X t) + ((u+d)*e,-(2*l)*e)) t := by
  intro Γ A B J F X e
  obtain ⟨de,v,w,dD,dP,m⟩ := sol
  obtain ⟨hx, hs⟩ := reduction u d h g k l (E t) (D t) (P t) (k*P t-l*E t) v w ha hh hl m rfl
  rw [bloch] at m
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) m
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) m
  simp at h₁ h₂
  have hv : v = u-d-(u+d)*D t-g*E t*P t := by linarith
  have hw : w = F t-Γ*P t := by unfold F Γ; linarith
  refine ⟨hv ▸ dD, hw ▸ dP, ?_, ?_⟩
  · rw [hv] at dD
    exact (de.const_mul g).mul dD
  have hg : 0 < Γ := by unfold Γ; linarith
  have eq : J*E t*k*w/(l*Γ) = e := by
    unfold e J B
    rw [← hw]
    field_simp
  change A*B*v = _ at hx
  change J*E t*(k*P t-l*E t)/l = (B*D t-1)*(J*E t^2) - J*E t*k*w/(l*Γ) at hs
  rw [eq] at hs
  have he : A*B*g*E t*w/Γ = e := by unfold e; rw [hw]
  change A*B*v = A*B*(u-d)-B*D t-B*D t*(J*E t^2)+A*B*g*E t*w/Γ at hx
  rw [he] at hx
  convert (dD.const_mul B).prodMk (intensity_derivative E t _ J de) using 1
  apply Prod.ext
  · have eq : (u+d)*A = 1 := mul_one_div_cancel ha.ne'
    simp only [Prod.fst_add, rates, X]
    linear_combination - (u+d)*hx + B*v*eq
  · simp only [Prod.snd_add, rates, X]
    rw [div_eq_iff hl.ne'] at hs
    linear_combination -2*hs

-- Scalar comparison via a positive integrating factor. Extend the
-- coefficient by its endpoint values to differentiate the primitive.
private theorem barrier {f c : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (init : 0 ≤ f 0) (hc : ContinuousOn c (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt f v t ∧ 0 ≤ v + c t*f t) :
    0 ≤ f T := by
  let g := (Icc (0:ℝ) T).domRestrict c ∘ projIcc 0 T ht
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  let G t := Real.exp (∫ z in (0:ℝ)..t, g z)
  have pos (t : ℝ) : 0 < G t := Real.exp_pos _
  have d (t : ℝ) (h : t ∈ Icc 0 T) :
      HasDerivAt (fun x => G x * f x) (G t*(deriv f t + c t*f t)) t ∧
      0 ≤ G t*(deriv f t + c t*f t) := by
    obtain ⟨v, dv, hv⟩ := hf t h
    have dg := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
    have eq : g t = c t := by simp [g, projIcc_of_mem ht h, domRestrict]
    rw [dv.deriv]
    refine ⟨?_, mul_nonneg (pos t).le hv⟩
    convert dg.exp.fun_mul dv using 1
    unfold G
    rw [eq]
    ring
  have mono : MonotoneOn (fun x => G x*f x) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => G x*(deriv f x + c x*f x))
      (convex_Icc _ _) (fun t h => (d t h).1.continuousAt.continuousWithinAt)
      (fun t h => (d t (interior_subset h)).1.hasDerivWithinAt)
      (fun t h => (d t (interior_subset h)).2)
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (pos 0).le init).trans
    (mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)) (pos T)

/-- From nonnegative initial data at nonnegative pump, both reduced
variables stay nonnegative. Their lifetime-weighted sum can grow at
most by the integrated pump. -/
theorem rates_positive {Y : ℝ → ℝ × ℝ} {a b r T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (ht : 0 ≤ T)
    (i : 0 ≤ (Y 0).1) (j : 0 ≤ (Y 0).2)
    (sol : ∀ t ∈ Icc 0 T, HasDerivAt Y (rates a b r (Y t)) t) :
    0 ≤ (Y T).1 ∧ 0 ≤ (Y T).2 ∧
    b*(Y T).1+a*(Y T).2 ≤ b*(Y 0).1+a*(Y 0).2 + a*b*r*T := by
  have cont : ContinuousOn Y (Icc 0 T) :=
    fun t h => (sol t h).continuousAt.continuousWithinAt
  have pos (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ (Y x).1 ∧ 0 ≤ (Y x).2 := by
    have sub : Icc 0 x ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right hx.2
    constructor
    · apply barrier (f := fun t => (Y t).1) (c := fun t => a*(1+(Y t).2)) hx.1 i
        (continuousOn_const.mul (continuousOn_const.add (cont.mono sub).snd))
      intro t h
      refine ⟨_, (sol t (sub h)).fst, ?_⟩
      simp only [rates]
      linarith only [mul_nonneg ha.le hr]
    · apply barrier (f := fun t => (Y t).2) (c := fun t => -b*((Y t).1-1)) hx.1 j
        (continuousOn_const.mul ((cont.mono sub).fst.sub continuousOn_const))
      intro t h
      refine ⟨_, (sol t (sub h)).snd, ?_⟩
      simp only [rates]
      linarith
  obtain ⟨hp,hq⟩ := pos T (right_mem_Icc.mpr ht)
  refine ⟨hp,hq,sub_nonneg.mp ?_⟩
  apply barrier (f := fun t => b*(Y 0).1+a*(Y 0).2 + a*b*r*t - (b*(Y t).1+a*(Y t).2))
    (c := fun _ => 0) ht (by simp) continuousOn_const
  intro t h
  have dx : HasDerivAt (fun s => (Y s).1) (rates a b r (Y t)).1 t := (sol t h).fst
  have dy : HasDerivAt (fun s => (Y s).2) (rates a b r (Y t)).2 t := (sol t h).snd
  have d := (((hasDerivAt_id' t).const_mul (a*b*r)).const_add (b*(Y 0).1+a*(Y 0).2)).sub
    ((dx.const_mul b).add (dy.const_mul a))
  refine ⟨_, d, ?_⟩
  simp only [rates]
  linarith only [mul_nonneg (mul_pos ha hb).le (add_nonneg (pos t h).1 (pos t h).2)]

/-- The Bloch disk and a cavity amplitude bound are invariant. One
can take U = max |E(0)| (|k|/l), since the polarisation has modulus
at most one and the passive cavity leaks at rate l. -/
theorem cavity_bounds {u d h g k l U T : ℝ} {E D P : ℝ → ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) (ha : 0 < u+d) (hh : 0 ≤ h) (hl : 0 < l)
    (ht : 0 ≤ T) (init : D 0 ^ 2 + P 0 ^ 2 ≤ 1) (hE : |E 0| ≤ U) (hk : |k| ≤ l*U)
    (sol : ∀ t ∈ Icc 0 T, coupled u d h g k l E D P t) :
    |D T| ≤ 1 ∧ |P T| ≤ 1 ∧ |E T| ≤ U := by
  have disk (x : ℝ) (hx : x ∈ Icc 0 T) : |D x| ≤ 1 ∧ |P x| ≤ 1 := by
    have sub : Icc 0 x ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right hx.2
    have b := physical D P (fun t => g*E t) u d h x hu hd hh hx.1 init
      (fun t h => ((sol t (sub h)).derivatives ha hh hl).1)
      (fun t h => ((sol t (sub h)).derivatives ha hh hl).2.1)
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (D x), sq_nonneg (P x)]
  have force (t : ℝ) (ht : t ∈ Icc 0 T) : |k*P t| ≤ l*U := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg k) (disk t ht).2).trans hk
  obtain ⟨b,c⟩ := disk T (right_mem_Icc.mpr ht)
  refine ⟨b,c,abs_le.mpr ⟨?_,?_⟩⟩
  · apply neg_le_iff_add_nonneg.mpr
    apply barrier (f := fun t => E t+U) (c := fun _ => l) ht
      (neg_le_iff_add_nonneg.mp (abs_le.mp hE).1) continuousOn_const
    intro t h
    exact ⟨_, (sol t h).1.add_const U, by linarith only [(abs_le.mp (force t h)).1]⟩
  · apply sub_nonneg.mp
    apply barrier (f := fun t => U-E t) (c := fun _ => l) ht
      (sub_nonneg.mpr (abs_le.mp hE).2) continuousOn_const
    intro t h
    exact ⟨_, (sol t h).1.const_sub U, by linarith only [(abs_le.mp (force t h)).2]⟩

private theorem drive_bound {u d g k l E D P U : ℝ}
    (he : |E| ≤ U) (hd : |D| ≤ 1) (hp : |P| ≤ 1) :
    |g*(k*P-l*E)*D + g*E*(u-d-(u+d)*D-g*E*P)| ≤
      |g| *(|k|+|l| *U) + |g| *U*(|u-d|+|u+d|+|g| *U) := by
  have hU := (abs_nonneg _).trans he
  have b : |k*P-l*E| ≤ |k|+|l| *U := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp)
      (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  have c : |u-d-(u+d)*D-g*E*P| ≤ |u-d|+|u+d|+|g| *U := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    apply add_le_add
    · apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hd)
    · exact (mul_le_of_le_one_right (by positivity) hp).trans
        (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul (g*E), abs_mul g E]
  apply add_le_add
  · exact (mul_le_of_le_one_right (by positivity) hd).trans
      (mul_le_mul_of_nonneg_left b (abs_nonneg _))
  · gcongr

open scoped Matrix.Norms.Frobenius

/-- Equivalently, the atom's instantaneous change is the tangent of a
dipole rotation and three fresh ancillary interactions, evaluated at
the current field. This uses the small-duration derivative of a step. -/
theorem coupled_iff_step {u d h g k l t : ℝ} {E D P : ℝ → ℝ} :
    coupled u d h g k l E D P t ↔
    HasDerivAt E (k*P t-l*E t) t ∧
    ∃ v w, HasDerivAt D v t ∧ HasDerivAt P w t ∧
      HasDerivAt (Microscopic.step (g*E t/2) u d h (state (D t) (P t)))
        !![v/2,w/2;w/2,-v/2] 0 := by
  have h₀ := (Microscopic.step_generator (g*E t/2) u d h (state (D t) (P t))).2
  rw [mul_div_cancel₀ _ two_ne_zero] at h₀
  constructor
  · rintro ⟨de,v,w,dv,dw,m⟩
    exact ⟨de,v,w,dv,dw,h₀.congr_deriv m.symm⟩
  · rintro ⟨de,v,w,dv,dw,m⟩
    exact ⟨de,v,w,dv,dw,m.unique h₀⟩

/-- Uniform finite-time trajectory estimate from physical initial data.
Assume solutions of the coupled equations and of the class-B model at
nonnegative pump. U can be max |E(0)| (|k|/l). All other bounds follow
from the rates and initial data. The two trajectories may start apart.
For example the bright solution of Medium and Y = (1,2) give matched
data and zero initial layer. -/
theorem trajectory {u d h g k l U T : ℝ} {E D P : ℝ → ℝ} {Y : ℝ → ℝ × ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) (ha : 0 < u+d) (hh : 0 ≤ h) (hl : 0 < l)
    (init : D 0 ^ 2 + P 0 ^ 2 ≤ 1) (hE : |E 0| ≤ U) (hk : |k| ≤ l*U)
    (i : 0 ≤ (Y 0).1) (j : 0 ≤ (Y 0).2)
    (sol : ∀ t ∈ Icc 0 T, coupled u d h g k l E D P t) :
    let Γ := (u+d)/2+h
    let a := u+d
    let b := 2*l
    let A := 1/a
    let B := g*k/(Γ*l)
    let J := A*g^2/Γ
    let r := A*B*(u-d)
    let X z := (B*D z, J*E z^2)
    let R := max |B| ((b*(Y 0).1+a*(Y 0).2+a*b*r*T)/a)
    let C := |A*B*g| * U
    let M := |g| * (|k|+|l| * U) + |g| * U*(|u-d|+|u+d|+|g| * U)
    0 ≤ r → (∀ t ∈ Icc 0 T, HasDerivAt Y (rates a b r (Y t)) t) →
    ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤
      (‖X 0 - Y 0‖ + (|a|+|b|) * C*(M*T + |g*E 0*D 0-Γ*P 0|)/Γ^2) *
        Real.exp ((|a|+|b|) * (1+2*R)*T) := by
  intro Γ a b A B J r X R C M hr hy t ht
  have hg : 0 < Γ := by unfold Γ; linarith
  have hb : 0 < b := by unfold b; positivity
  have hU := (abs_nonneg _).trans hE
  have bounds (z : ℝ) (hz : z ∈ Icc 0 T) :=
    cavity_bounds hu hd ha hh hl hz.1 init hE hk
      (fun y h => sol y (Icc_subset_Icc_right hz.2 h))
  have derivs (z : ℝ) (hz : z ∈ Icc 0 T) := (sol z hz).derivatives ha hh hl
  let dF z := g*(k*P z-l*E z)*D z+g*E z*(u-d-(u+d)*D z-g*E z*P z)
  refine elimination (q := fun z => A*B*g*E z) (F := fun z => g*E z*D z)
    (dF := dF) (P := P) (X := X) (R := R) (C := C) (M := M) hg
    (by unfold C; positivity) (by unfold M; positivity)
    (fun z h => (derivs z h).2.1) (fun z h => (derivs z h).2.2.1) ?_ ?_
    (fun z h => (derivs z h).2.2.2) hy ?_ ht
  · intro z hz
    obtain ⟨d,p,e⟩ := bounds z hz
    exact drive_bound e d p
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bounds z hz).2.2 (abs_nonneg _)
  · intro z hz
    obtain ⟨x,y,w⟩ := rates_positive ha hb hr hz.1 i j
      (fun s hs => hy s (Icc_subset_Icc_right hz.2 hs))
    constructor
    · change |B*D z| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bounds z hz).1).trans (le_max_left _ _)
    · rw [abs_of_nonneg y]
      apply le_trans _ (le_max_right _ _)
      rw [le_div_iff₀ ha]
      have hz' := mul_le_mul_of_nonneg_left hz.2 (mul_nonneg (mul_pos ha hb).le hr)
      unfold a at *
      linarith only [w, hz', mul_nonneg hb.le x]

/-- A singular limit with fixed slow rates. Allow the fast drive F and
its derivative to grow linearly with Γ. Assume a common box for the
two indicated coordinates, bounded coupling q and matched *slow* data.
Even a bounded nonzero mismatch in F(0)/Γ − P(0) is allowed. On each
fixed interval the slow trajectories converge uniformly. -/
theorem fast_limit {X : ℝ → ℝ → ℝ × ℝ} {Y : ℝ → ℝ × ℝ} {P F dF q : ℝ → ℝ → ℝ}
    {a b r R C M D T : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt Y (rates a b r (Y t)) t)
    (init : ∀ Γ > 0, X Γ 0 = Y 0 ∧ |F Γ 0-Γ*P Γ 0| ≤ Γ*D)
    (sol : ∀ Γ > 0, ∀ t ∈ Icc 0 T,
      HasDerivAt (P Γ) (F Γ t - Γ*P Γ t) t ∧ HasDerivAt (F Γ) (dF Γ t) t ∧
      |dF Γ t| ≤ Γ*M ∧ |q Γ t| ≤ C ∧ |(X Γ t).1| ≤ R ∧ |(Y t).2| ≤ R ∧
      HasDerivAt (X Γ) (rates a b r (X Γ t) +
        (a*(q Γ t*(F Γ t-Γ*P Γ t)/Γ), -b*(q Γ t*(F Γ t-Γ*P Γ t)/Γ))) t) :
    TendstoUniformlyOn X Y atTop (Icc 0 T) := by
  let K := (|a|+|b|) * C*(M*T+D)*Real.exp ((|a|+|b|) * (1+2*R)*T)
  have lim : Tendsto (fun Γ : ℝ => K/Γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with Γ hs hg
  intro t ht
  rw [dist_comm, dist_eq_norm]
  have h := sol Γ hg
  have aux := elimination hg hc (mul_nonneg hg.le hm)
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.1)
    (fun z hz => (h z hz).2.2.1) (fun z hz => (h z hz).2.2.2.1)
    (fun z hz => (h z hz).2.2.2.2.2.2) hy
    (fun z hz => ⟨(h z hz).2.2.2.2.1,(h z hz).2.2.2.2.2.1⟩) ht
  rw [(init Γ hg).1, sub_self, norm_zero, zero_add] at aux
  apply lt_of_le_of_lt (aux.trans _) hs
  dsimp [K]
  have eq : (|a|+|b|) * C*(M*T+D)*Real.exp ((|a|+|b|) * (1+2*R)*T)/Γ =
      (|a|+|b|) * C*(Γ*M*T+Γ*D)/Γ^2 * Real.exp ((|a|+|b|) * (1+2*R)*T) := by
    field_simp
  rw [eq]
  gcongr
  exact (init Γ hg).2

end PhyslibElectromagnetism.Laser
