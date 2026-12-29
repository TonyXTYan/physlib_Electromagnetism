/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Etalon
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Airy reflection from a differential Maxwell boundary problem

Take transverse peak phasors Eₓ in V/m and Hᵧ in A/m with exp(−iωt).
A homogeneous lossless slab fills [0,L] in metres. The fields below are
smooth extensions of its interior traces, not differentiable across jumps
of material coefficients. No propagating-wave ansatz is imposed inside.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.MaxwellSlab
open Complex Set

/-- The two transverse source-free curl equations for a single frequency,
with constant absolute permittivity and permeability in SI. -/
def curls (E H : ℝ → ℂ) (ε μ ω L : ℝ) : Prop :=
  ∀ z ∈ Icc 0 L, HasDerivAt E (I*ω*μ*H z) z ∧ HasDerivAt H (I*ω*ε*E z) z

/-- A differentiable mode with constant complex logarithmic growth rate q
per metre propagates by the exponential multiplier, including zero field. -/
theorem transport (f : ℝ → ℂ) (q : ℂ) (L : ℝ) (hl : 0 ≤ L)
    (h : ∀ z ∈ Icc 0 L, HasDerivAt f (q*f z) z) :
    f L = exp (q*L)*f 0 := by
  let g (z : ℝ) := exp (q*(L-z : ℝ))*f z
  have dg (z : ℝ) (hz : z ∈ Icc 0 L) : HasDerivAt g 0 z := by
    have d := (((((hasDerivAt_id' z).const_sub L).ofReal_comp).const_mul q).cexp).mul (h z hz)
    convert d using 1
    push_cast
    ring
  have eq := constant_of_has_deriv_right_zero
    (show ContinuousOn g (Icc 0 L) from fun z hz => (dg z hz).continuousAt.continuousWithinAt)
    (fun z hz => (dg z (mem_Icc_of_Ico hz)).hasDerivWithinAt) L (right_mem_Icc.mpr hl)
  simpa [g] using eq

/-- The curl equations force forward and backward transport of H ± YE.
Here Y² = ε/μ, with positive Y for the physical branch. -/
theorem propagate (E H : ℝ → ℂ) (ε μ ω L Y : ℝ) (hl : 0 ≤ L)
    (hy : μ*Y^2 = ε) (h : curls E H ε μ ω L) :
    let p := exp (I*ω*μ*Y*L)
    H L + Y*E L = p*(H 0 + Y*E 0) ∧ H 0 - Y*E 0 = p*(H L - Y*E L) := by
  subst ε
  let q : ℂ := I*ω*μ*Y
  have fw := transport (fun z => H z + Y*E z) q L hl (by
    intro z hz
    convert (h z hz).2.add ((h z hz).1.const_mul (Y : ℂ)) using 1
    unfold q
    push_cast
    ring)
  have bw := transport (fun z => H z - Y*E z) (-q) L hl (by
    intro z hz
    convert (h z hz).2.sub ((h z hz).1.const_mul (Y : ℂ)) using 1
    unfold q
    push_cast
    ring)
  refine ⟨fw, ?_⟩
  change H 0 - Y*E 0 = exp (q*L) * (H L - Y*E L)
  rw [bw, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]

private theorem eliminate (S D a p r t : ℂ) (hs : S ≠ 0) (ha : a*S = D)
    (f : S*t = p*(S-D*r)) (b : D-S*r = p*(D*t))
    (hn : 1-a*a*p^2 ≠ 0) :
    r = (a-a*p^2)/(1-a*a*p^2) := by
  subst D
  rw [eq_div_iff hn]
  apply mul_left_cancel₀ hs
  linear_combination -b - p*a*f

/-- Unit incident field from a medium of admittance y, the same medium
beyond the slab, no incoming light from the right, no sheet sources.
The four boundary values express tangential field continuity. The
reflection amplitude follows for every solution, including at resonance.
For y = Y, E = exp(iωμYz), H = YE is a matched solution. -/
theorem reflection (E H : ℝ → ℂ) (ε μ ω L y : ℝ) (he : 0 < ε) (hm : 0 < μ)
    (hl : 0 ≤ L) (hy : 0 < y) (h : curls E H ε μ ω L)
    (r t : ℂ) (e₀ : E 0 = 1+r) (h₀ : H 0 = y*(1-r))
    (eL : E L = t) (hL : H L = y*t) :
    let Y := Real.sqrt (ε/μ)
    let a : ℂ := ↑((y-Y)/(y+Y))
    let p := exp (I*ω*μ*Y*L)
    r = (a-a*p^2)/(1-a*a*p^2) := by
  let Y := Real.sqrt (ε/μ)
  have hp : 0 < Y := by unfold Y; positivity
  have hs : 0 < y+Y := by positivity
  have eq : μ*Y^2 = ε := by
    unfold Y
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨f,b⟩ := propagate E H ε μ ω L Y hl eq h
  rw [hL,eL,h₀,e₀] at f b
  let p := exp (I*ω*μ*Y*L)
  let a : ℂ := ↑((y-Y)/(y+Y))
  have ha : ‖a‖ < 1 := by
    unfold a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_lt_one hs, abs_lt]
    constructor <;> linarith
  have hu : ‖p‖ = 1 := by simp [p, Complex.norm_exp]
  have hn : 1-a*a*p^2 ≠ 0 := by
    have lt : ‖a*a*p^2‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, hu, one_pow, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg a) ha.le).trans_lt ha
    exact sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at lt; exact lt.ne rfl)
  have sn : (y : ℂ)+Y ≠ 0 := by exact_mod_cast hs.ne'
  refine eliminate (y+Y) (y-Y) a p r t sn ?_ ?_ ?_ hn
  · unfold a
    push_cast
    exact div_mul_cancel₀ _ sn
  · unfold p
    linear_combination f
  · unfold p
    linear_combination b

/-- Integral form of a transverse curl law, accumulated from the left face. -/
def accumulate (a q : ℂ) (f : ℝ → ℂ) (z : ℝ) := a + q*(∫ s in (0 : ℝ)..z, f s)

private theorem derivative (a q : ℂ) (f : ℝ → ℂ) (hf : Continuous f) (z : ℝ) :
    HasDerivAt (accumulate a q f) (q*f z) z :=
  ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 z)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_mul q).const_add a

/-- Integral Faraday and Ampère balances measured from the incident
medium to every section and through to the exit medium imply the Airy
reflected power. Only continuity of the interior profiles is needed
(extend them continuously off the interval). The two exterior media
share positive admittance y. The flux ratio thus equals |r|². -/
theorem airy_from_integrals (E H : ℝ → ℂ) (ε μ ω L y : ℝ) (he : 0 < ε) (hm : 0 < μ)
    (hl : 0 ≤ L) (hy : 0 < y) (ce : Continuous E) (ch : Continuous H) (r t : ℂ)
    (faraday : ∀ z ∈ Icc 0 L, E z = accumulate (1+r) (I*ω*μ) H z)
    (ampere : ∀ z ∈ Icc 0 L, H z = accumulate (y*(1-r)) (I*ω*ε) E z)
    (exitE : t = accumulate (1+r) (I*ω*μ) H L)
    (exitH : y*t = accumulate (y*(1-r)) (I*ω*ε) E L) :
    let Y := Real.sqrt (ε/μ)
    let a := (y-Y)/(y+Y)
    let p := exp (I*ω*μ*Y*L)
    normSq r = ((a-a)^2+4*(a*a)*((1-(p^2).re)/2)) / Etalon.airy (a*a) ((1-(p^2).re)/2) := by
  let F := accumulate (1+r) (I*ω*μ) H
  let G := accumulate (y*(1-r)) (I*ω*ε) E
  have h : curls F G ε μ ω L := by
    intro z hz
    rw [show G z = H z from (ampere z hz).symm, show F z = E z from (faraday z hz).symm]
    exact ⟨derivative _ _ _ ch z, derivative _ _ _ ce z⟩
  have scattering := reflection F G ε μ ω L y he hm hl hy h r t
    (by simp [F, accumulate]) (by simp [G, accumulate]) exitE.symm exitH.symm
  let Y := Real.sqrt (ε/μ)
  let p := exp (I*ω*μ*Y*L)
  let a := (y-Y)/(y+Y)
  have un : (p^2).re^2 + (p^2).im^2 = 1 := by
    rw [sq, sq (p^2).im, ← normSq_apply, normSq_eq_norm_sq]
    simp [p, Complex.norm_exp]
  have out := Etalon.reflected a a _ _ un
  rw [Complex.re_add_im] at out
  rw [scattering]
  exact out

/-- Complex notation for the two quadratures at angular frequency ω.
The real observable is the real part. -/
def harmonic (ω : ℝ) (a : ℂ) (t : ℝ) := a*exp (-I*ω*t)

/-- For a transverse loop of unit width the integrated curl equation
says field difference equals minus the time derivative of enclosed
flux. With harmonic flux this forces the accumulated field. Use m = μ
for Faraday and m = ε for the signed Ampère equation. -/
theorem loop (ω m z : ℝ) (left right : ℂ) (f : ℝ → ℂ)
    (law : HasDerivAt (harmonic ω (m*(∫ s in (0 : ℝ)..z, f s))) (left-right) 0) :
    right = accumulate left (I*ω*m) f z := by
  have hd := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (-I*ω)).cexp).const_mul
    ((m : ℂ)*(∫ s in (0 : ℝ)..z, f s))
  have eq := law.unique hd
  simp only [ofReal_zero, mul_zero, exp_zero, ofReal_one, mul_one, one_mul] at eq
  unfold accumulate
  linear_combination -eq

/-- A progressive transverse wave in a uniform medium has H = Y E
and a regressive one has H = −Y E, as follows from the curl pairs.
Here k is the signed wave number and the electric amplitude is nonzero.
No speed or impedance relation is assumed. -/
theorem dispersion (E H : ℂ) (k ω μ ε : ℝ) (he : E ≠ 0) (hw : 0 < ω) (hm : 0 < μ)
    (faraday : k*E = ω*μ*H) (ampere : k*H = ω*ε*E) :
    k^2 = ω^2*μ*ε ∧ H = (↑(k/(ω*μ)) : ℂ)*E := by
  have kn : (k : ℂ)^2 = (ω : ℂ)^2*μ*ε := by
    apply mul_right_cancel₀ he
    linear_combination (k : ℂ)*faraday + (ω*μ : ℂ)*ampere
  constructor
  · exact_mod_cast kn
  · have hn : (ω : ℂ)*μ ≠ 0 := by exact_mod_cast (mul_pos hw hm).ne'
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hn, faraday, mul_comm H]

/-- Cycle average of the real signed Poynting flux Eₓ Hᵧ of a running
wave with signed admittance y. The integral is in carrier phase. -/
theorem cycle_flux (y : ℝ) (a : ℂ) :
    (∫ θ in (0:ℝ)..2*Real.pi, y*(a.re*Real.cos θ+a.im*Real.sin θ)^2)/(2*Real.pi) =
      y*normSq a/2 := by
  have poly (θ : ℝ) : y*(a.re*Real.cos θ+a.im*Real.sin θ)^2 =
      (y*a.re^2)*Real.cos θ^2 + (y*a.im^2)*Real.sin θ^2 +
      (2*y*a.re*a.im)*(Real.sin θ*Real.cos θ) := by ring
  simp_rw [poly]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  · simp only [Real.sin_two_pi, Real.sin_zero, normSq_apply]
    have := Real.pi_pos
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem integrated (f g : ℝ → ℂ) (q : ℂ) (hg : Continuous g)
    (h : ∀ z, HasDerivAt f (q*g z) z) (z : ℝ) :
    f z = accumulate (f 0) q g z := by
  have ih := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := z) (f := f) (f' := fun x => q*g x)
    (fun x _ => h x) ((continuous_const.mul hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at ih
  unfold accumulate
  rw [ih]
  ring

/-- The integral boundary problem has a solution for every pair of
positive admittances. This construction uses two travelling waves.
The necessity proof above applies even to solutions given without
such a decomposition. The end traces use a unit incident wave. -/
theorem existence (ε μ ω L y : ℝ) (he : 0 < ε) (hm : 0 < μ) (hy : 0 < y) :
    ∃ (E H : ℝ → ℂ) (r t : ℂ), Continuous E ∧ Continuous H ∧
      (∀ z ∈ Icc 0 L, E z = accumulate (1+r) (I*ω*μ) H z) ∧
      (∀ z ∈ Icc 0 L, H z = accumulate (y*(1-r)) (I*ω*ε) E z) ∧
      t = accumulate (1+r) (I*ω*μ) H L ∧
      y*t = accumulate (y*(1-r)) (I*ω*ε) E L := by
  let Y := Real.sqrt (ε/μ)
  have hp : 0 < Y := by unfold Y; positivity
  have eq : (μ : ℂ)*Y^2 = ε := by
    have h : μ*Y^2 = ε := by
      unfold Y
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    exact_mod_cast h
  let q := I*ω*μ*Y
  let p := exp (q*L)
  let S : ℂ := y+Y
  let D : ℂ := y-Y
  let Z := S^2-D^2*p^2
  have nz : Z ≠ 0 := by
    have hu : ‖p‖ = 1 := by simp [p,q,Complex.norm_exp]
    apply sub_ne_zero.mpr
    intro h
    have e := congrArg norm h
    rw [norm_pow, norm_mul, norm_pow, norm_pow, hu, one_pow, mul_one] at e
    have hs : S = ↑(y+Y) := by simp [S]
    have hd : D = ↑(y-Y) := by simp [D]
    rw [hs,hd,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs] at e
    linarith [mul_pos hy hp]
  let A := 2*(y:ℂ)*S/Z
  let B := -(2*(y:ℂ)*D*p^2)/Z
  let F (z : ℝ) := A*exp (q*z)
  let G (z : ℝ) := B*exp (-q*z)
  let E (z : ℝ) := F z+G z
  let H (z : ℝ) := (Y:ℂ)*(F z-G z)
  have df (z : ℝ) : HasDerivAt F (q*F z) z := by
    convert (((hasDerivAt_id' z).ofReal_comp.const_mul q).cexp.const_mul A) using 1
    simp only [F, ofReal_one]; ring
  have dg (z : ℝ) : HasDerivAt G (-q*G z) z := by
    convert (((hasDerivAt_id' z).ofReal_comp.const_mul (-q)).cexp.const_mul B) using 1
    simp only [G, ofReal_one]; ring
  have de (z : ℝ) : HasDerivAt E (I*ω*μ*H z) z := by
    convert (df z).add (dg z) using 1
    unfold H q
    ring
  have dh (z : ℝ) : HasDerivAt H (I*ω*ε*E z) z := by
    convert ((df z).sub (dg z)).const_mul (Y : ℂ) using 1
    rw [← eq]
    unfold E q
    ring
  have ce : Continuous E := continuous_iff_continuousAt.mpr fun z => (de z).continuousAt
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun z => (dh z).continuousAt
  have left : H 0 = y*(1-(E 0-1)) := by
    simp only [H,E,F,G,ofReal_zero,mul_zero,exp_zero,mul_one,A,B]
    field_simp
    unfold Z S D
    ring
  have right : H L = y*E L := by
    have hb : G L = -(2*(y:ℂ)*D*p)/Z := by
      change B*exp (-q*L) = _
      rw [neg_mul,exp_neg]
      change B*p⁻¹ = _
      have np : p ≠ 0 := exp_ne_zero _
      unfold B
      field_simp
    change (Y:ℂ)*(A*p-G L) = y*(A*p+G L)
    rw [hb]
    unfold A S D
    ring
  refine ⟨E,H,E 0-1,E L,ce,ch,?_,?_,?_,?_⟩
  · intro z _
    rw [show (1:ℂ)+(E 0-1) = E 0 by ring]
    exact integrated E H _ ch de z
  · intro z _
    rw [← left]
    exact integrated H E _ ce dh z
  · rw [show (1:ℂ)+(E 0-1) = E 0 by ring]
    exact integrated E H _ ch de L
  · rw [← right, ← left]
    exact integrated H E _ ce dh L

end PhyslibElectromagnetism.MaxwellSlab
