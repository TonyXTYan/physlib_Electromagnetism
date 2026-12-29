/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Action
public import PhyslibElectromagnetism.Discrete.Gauss
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Maxwell evolution on spatial slices

Choose an oriented chart (t,x¹,x²,x³), signature (−,+,+,+), G = c = 1 and
Gaussian charge. Here B and D are coordinate flux densities and E and H
are spatial covectors. No orthonormal frame, zero shift or static metric is
assumed. The operator `curl3` uses the alternating symbol, with all volume
factors absorbed into the fields and sources. In particular, on a changing
metric it is the density D whose coordinate time derivative occurs in Ampère's
law. For example, in Cartesian Minkowski coordinates the densities reduce to
the usual B and E.

The local calculus comes from PhyslibAlpha. We work on a regular chart and
use only local smoothness so coordinate singularities elsewhere do not enter.
No shock or sheet source is included.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Slice

open SpaceTime Filter Topology

/-- Time coordinate index. -/
abbrev time : Idx := Sum.inl 0

/-- Spatial coordinate index. -/
abbrev space (i : Fin 3) : Idx := Sum.inr i

/-- Three coordinate components as functions on spacetime. -/
abbrev Triple := Fin 3 → SpaceTime 3 → ℝ

/-- Electric covector Eᵢ = Fᵢ₀. -/
def electric (F : SpaceTime 3 → Tensor) : Triple := fun i x => F x (space i) time

/-- Flux of the two-form through a positively oriented coordinate face.
Applied to F this is B, and applied to √(−g) F raised it is H. -/
def axial (F : SpaceTime 3 → Tensor) : Triple :=
  fun i x => F x (space (i+1)) (space (i+2))

/-- Electric displacement density Dⁱ = √(−g) F⁰ⁱ for G = √(−g) F raised. -/
def displacement (G : SpaceTime 3 → Tensor) : Triple := fun i x => G x time (space i)

/-- Coordinate divergence of a vector density. -/
def div3 (V : Triple) (x : SpaceTime 3) : ℝ := ∑ i, ∂_ (space i) (V i) x

/-- Coordinate curl of a spatial covector. -/
def curl3 (V : Triple) : Triple :=
  fun i x => ∂_ (space (i+1)) (V (i+2)) x - ∂_ (space (i+2)) (V (i+1)) x

/-- Four-current density including the Gaussian factor 4π. -/
def source (w : SpaceTime 3 → ℝ) (J : SpaceTime 3 → Form) (i : Idx) (x : SpaceTime 3) : ℝ :=
  4 * Real.pi * w x * J x i

variable {F G : SpaceTime 3 → Tensor} {x : SpaceTime 3}

/-- The purely spatial component of dF = 0 is magnetic Gauss. -/
theorem magnetic_gauss (h : closed F x) : div3 (axial F) x = 0 := by
  rw [div3, Fin.sum_univ_three]
  exact h (space 0) (space 1) (space 2)

private theorem flip_deriv (hs : ∀ y i j, F y i j = -F y j i) (a b c : Idx) :
    ∂_ a (fun y => F y b c) x = -∂_ a (fun y => F y c b) x := by
  rw [show (fun y => F y b c) = fun y => -F y c b from funext fun y => hs y b c]
  exact deriv_neg_at _ _ _

private theorem zero_deriv (hs : ∀ y i j, F y i j = -F y j i) (a b : Idx) :
    ∂_ a (fun y => F y b b) x = 0 := by
  linarith only [flip_deriv (x := x) hs a b b]

/-- The components with one time index give Faraday's evolution law. -/
theorem faraday (hs : ∀ y i j, F y i j = -F y j i) (h : closed F x) (i : Fin 3) :
    ∂_ time (axial F i) x = -curl3 (electric F) i x := by
  have e := h time (space (i+1)) (space (i+2))
  rw [flip_deriv hs _ time] at e
  unfold axial electric curl3
  linarith only [e]

/-- The temporal divergence component is minus the divergence of D. -/
theorem time_component (hs : ∀ y i j, G y i j = -G y j i) :
    divergence G x time = -div3 (displacement G) x := by
  rw [divergence, Fintype.sum_sum_type, Fin.sum_univ_one, zero_deriv hs, zero_add,
    div3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => flip_deriv hs _ _ _

/-- Spatial divergence components split into ∂ₜD − curl H. -/
theorem space_component (hs : ∀ y i j, G y i j = -G y j i) (i : Fin 3) :
    divergence G x (space i) = ∂_ time (displacement G i) x - curl3 (axial G) i x := by
  rw [divergence, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  change ∂_ time (displacement G i) x + _ = _
  rw [sub_eq_add_neg, add_right_inj]
  have step : ∀ a b c : Fin 3,
      ∂_ (space b) (fun y => G y (space b) (space a)) x +
      ∂_ (space c) (fun y => G y (space c) (space a)) x =
      -(∂_ (space b) (fun y => G y (space a) (space b)) x -
        ∂_ (space c) (fun y => G y (space c) (space a)) x) := by
    intro a b c
    rw [flip_deriv hs (space b) (space b) (space a)]
    ring
  fin_cases i <;> simp only [space, Fin.reduceFinMk, zero_deriv hs, zero_add, add_zero]
  · exact step 0 1 2
  · exact (add_comm _ _).trans (step 1 2 0)
  · exact step 2 0 1

/-- Both constraints and both evolution laws follow from spacetime Maxwell
equations. The inverse metric gi and volume density w enter only through
G = √(−g) F raised and the densitised charge and current. -/
theorem split_maxwell (w : SpaceTime 3 → ℝ) (gi : SpaceTime 3 → Tensor)
    (J : SpaceTime 3 → Form) (hs : ∀ y i j, F y i j = -F y j i) (h : closed F x)
    (ha : ∀ j, divergence (flux w gi F) x j = -(4 * Real.pi) * w x * J x j) :
    let G := flux w gi F
    div3 (axial F) x = 0 ∧ div3 (displacement G) x = source w J time x ∧
    (∀ i, ∂_ time (axial F i) x = -curl3 (electric F) i x) ∧
    (∀ i, ∂_ time (displacement G i) x = curl3 (axial G) i x - source w J (space i) x) := by
  have hg : ∀ y i j, flux w gi F y i j = -flux w gi F y j i := by
    intro y i j
    unfold flux
    rw [raise_skew _ _ (hs y) i j, mul_neg]
  refine ⟨magnetic_gauss h, ?_, faraday hs h, ?_⟩
  · have e := ha time
    rw [time_component hg] at e
    unfold source
    linarith only [e]
  · intro i
    have e := ha (space i)
    rw [space_component hg] at e
    unfold source
    linarith only [e]

/-- All four equations from stationarity of the covariant action and a
locally C² potential. The magnetic constraint and Faraday update follow
from d²A = 0. No Maxwell equation is required as input. -/
theorem split_of_action {U : Set (SpaceTime 3)} {w : SpaceTime 3 → ℝ}
    {gi : SpaceTime 3 → Tensor} {A J : SpaceTime 3 → Form}
    (hr : RegularAction U w gi (field A) J) (hs : stationary U w gi (field A) J)
    (hx : x ∈ U) (ha : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x) :
    let F := field A
    let G := flux w gi F
    div3 (axial F) x = 0 ∧ div3 (displacement G) x = source w J time x ∧
    (∀ i, ∂_ time (axial F i) x = -curl3 (electric F) i x) ∧
    (∀ i, ∂_ time (displacement G i) x = curl3 (axial G) i x - source w J (space i) x) :=
  split_maxwell w gi J (field_skew A) (bianchi ha) ((stationary_iff hr).mp hs x hx)

variable {B E D H J : Triple} {ρ : SpaceTime 3 → ℝ}

/-- A twice continuously differentiable spatial triple near the event. -/
def regular (U : Triple) (x : SpaceTime 3) : Prop :=
  ∀ i, ContDiffAt ℝ 2 (U i) x

private theorem div_diff (h : regular B x) : DifferentiableAt ℝ (div3 B) x := by
  exact DifferentiableAt.fun_sum (fun i _ => deriv_differentiableAt (space i) (h i))

private theorem curl_diff (h : regular E x) (i : Fin 3) :
    DifferentiableAt ℝ (curl3 E i) x :=
  (deriv_differentiableAt _ (h (i+2))).sub (deriv_differentiableAt _ (h (i+1)))

/-- Mixed derivatives cancel in the coordinate density formulation. -/
theorem div_curl (h : regular E x) : div3 (curl3 E) x = 0 := by
  have d (i j k : Fin 3) :
      ∂_ (space i) (fun y => ∂_ (space j) (E k) y - ∂_ (space k) (E j) y) x =
      ∂_ (space i) (∂_ (space j) (E k)) x - ∂_ (space k) (∂_ (space i) (E j)) x := by
    rw [deriv_sub_at _ (deriv_differentiableAt _ (h k)) (deriv_differentiableAt _ (h j)),
      deriv_comm_at (space i) (space k) (h j)]
  unfold div3 curl3
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add, d]
  ring

private theorem div_time (h : regular B x) :
    ∂_ time (div3 B) x = div3 (fun i => ∂_ time (B i)) x := by
  unfold div3
  rw [deriv_sum_at time (fun i => ∂_ (space i) (B i))
    (fun i => deriv_differentiableAt _ (h i))]
  exact Finset.sum_congr rfl fun i _ => deriv_comm_at _ _ (h i)

/-- A neighbourhood of the Faraday update alone suffices to preserve
the magnetic Gauss residual to first order, even if it is nonzero. -/
theorem magnetic_rate (hb : regular B x) (he : regular E x)
    (hf : ∀ᶠ y in 𝓝 x, ∀ i, ∂_ time (B i) y = -curl3 E i y) :
    ∂_ time (div3 B) x = 0 := by
  rw [div_time hb, ← neg_zero, ← div_curl he, div3, div3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← deriv_neg_at]
  exact deriv_congr_nhds _ (hf.mono fun y hy => hy i)

/-- The electric Gauss residual has rate minus the continuity residual.
The source terms ρ and J both contain 4π√(−g). -/
theorem electric_rate (hd : regular D x) (hh : regular H x)
    (hq : DifferentiableAt ℝ ρ x) (hj : ∀ i, DifferentiableAt ℝ (J i) x)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, ∂_ time (D i) y = curl3 H i y - J i y) :
    ∂_ time (fun y => div3 D y - ρ y) x = -(∂_ time ρ x + div3 J x) := by
  have e : div3 (fun i => ∂_ time (D i)) x = div3 (curl3 H) x - div3 J x := by
    unfold div3
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← deriv_sub_at _ (curl_diff hh i) (hj i)]
    exact deriv_congr_nhds _ (ha.mono fun y hy => hy i)
  rw [deriv_sub_at _ (div_diff hd) hq, div_time hd, e, div_curl hh]
  ring

/-- Conversely, imposing both electric equations throughout a neighbourhood
forces continuity of the densitised charge and current there. -/
theorem continuity (hd : regular D x) (hh : regular H x)
    (hq : DifferentiableAt ℝ ρ x) (hj : ∀ i, DifferentiableAt ℝ (J i) x)
    (hg : ∀ᶠ y in 𝓝 x, div3 D y = ρ y)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, ∂_ time (D i) y = curl3 H i y - J i y) :
    ∂_ time ρ x + div3 J x = 0 := by
  have h := electric_rate hd hh hq hj ha
  have e : (fun y => div3 D y - ρ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    hg.mono fun _ hy => sub_eq_zero.mpr hy
  rw [deriv_congr_nhds time e, deriv_const_at, eq_comm, neg_eq_zero] at h
  exact h

/-- Advance coordinate time by t at fixed spatial coordinates. This need
not be a physical observer's trajectory. -/
def advance (x : SpaceTime 3) (t : ℝ) : SpaceTime 3 :=
  x + t • Lorentz.Vector.basis time

open Set

private theorem unchanged {T : ℝ} {f : SpaceTime 3 → ℝ} (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (advance x t) ∧ ∂_ time f (advance x t) = 0) :
    f (advance x T) = f x := by
  have d (t : ℝ) (hₜ : t ∈ Icc 0 T) : HasDerivAt (f ∘ advance x) 0 t := by
    have e : HasDerivAt (advance x) (Lorentz.Vector.basis time) t := by
      unfold advance
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const (Lorentz.Vector.basis time)).const_add x
    rw [← (h t hₜ).2]
    exact (h t hₜ).1.hasFDerivAt.comp_hasDerivAt t e
  have eq := constant_of_has_deriv_right_zero
    (show ContinuousOn (f ∘ advance x) (Icc 0 T) from
      fun t hₜ => (d t hₜ).continuousAt.continuousWithinAt)
    (fun t hₜ => (d t (mem_Icc_of_Ico hₜ)).hasDerivWithinAt) T (right_mem_Icc.mpr ht)
  simpa [advance] using eq

/-- The evolution equations and densitised current continuity propagate
both Gauss constraints for finite coordinate time. In fact, both initial
residuals, including nonzero errors, persist unchanged. The equations
must hold on neighbourhoods of the time segment so their spatial
derivatives can be taken. -/
theorem propagate {T : ℝ} (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, let p := advance x t
      regular B p ∧ regular E p ∧ regular D p ∧ regular H p ∧
      DifferentiableAt ℝ ρ p ∧ (∀ i, DifferentiableAt ℝ (J i) p) ∧
      (∀ᶠ y in 𝓝 p, ∀ i, ∂_ time (B i) y = -curl3 E i y) ∧
      (∀ᶠ y in 𝓝 p, ∀ i, ∂_ time (D i) y = curl3 H i y - J i y) ∧
      ∂_ time ρ p + div3 J p = 0) :
    div3 B (advance x T) = div3 B x ∧
    div3 D (advance x T) - ρ (advance x T) = div3 D x - ρ x := by
  constructor
  · apply unchanged ht
    intro t hₜ
    obtain ⟨hb, he, _, _, _, _, hf, _, _⟩ := h t hₜ
    exact ⟨div_diff hb, magnetic_rate hb he hf⟩
  · apply unchanged (f := fun p => div3 D p - ρ p) ht
    intro t hₜ
    obtain ⟨_, _, hd, hh, hq, hj, _, ha, hc⟩ := h t hₜ
    exact ⟨(div_diff hd).sub hq, (electric_rate hd hh hq hj ha).trans (by rw [hc, neg_zero])⟩

section Discrete

variable {V : Type*} [NormedAddCommGroup V] (dx dy dz : V →+ V)
    (hxy : Function.Commute dx dy) (hyz : Function.Commute dy dz)
    (hzx : Function.Commute dz dx)

include hxy hyz hzx

/-- Exact error transport after n staggered updates of coordinate densities.
E, H and J denote time integrals over one step, including metric factors
where required. Commuting spatial differences are essential. No time
independence of the metric or constitutive solver is required. -/
theorem discrete_transport
    (B D E H J : ℕ → V × V × V) (q : ℕ → V)
    (hf : ∀ m, B (m+1) = B m - Discrete.curl dx dy dz (E m))
    (ha : ∀ m, D (m+1) = D m + Discrete.curl dx dy dz (H m) - J m) (n : ℕ) :
    Discrete.divergence dx dy dz (B n) = Discrete.divergence dx dy dz (B 0) ∧
    Discrete.divergence dx dy dz (D n) - q n =
      Discrete.divergence dx dy dz (D 0) - q 0 -
        ∑ m ∈ Finset.range n, (q (m+1) - q m + Discrete.divergence dx dy dz (J m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · have e (X Y : V × V × V) :
          Discrete.divergence dx dy dz (X - Y) =
            Discrete.divergence dx dy dz X - Discrete.divergence dx dy dz Y := by
        simp only [Discrete.divergence, Prod.fst_sub, Prod.snd_sub, map_sub]
        abel
      rw [hf, e, Discrete.div_curl dx dy dz hxy hyz hzx, sub_zero, ih.1]
    · have e := (Discrete.gauss_iff_continuity dx dy dz hxy hyz hzx
        (D n) (H n) (J n) (q n) (q n - Discrete.divergence dx dy dz (J n))).mpr (by abel)
      rw [← ha, ih.2] at e
      rw [Finset.sum_range_succ]
      rw [sub_eq_iff_eq_add.mp e]
      abel

/-- Finite-time convergence of the electric constraint. A per-step
continuity defect of size C h^(p+1) costs at most T C h^p by time T.
This controls the Gauss residual only, independently of wave errors. -/
theorem discrete_bound
    (B D E H J : ℕ → V × V × V) (q : ℕ → V)
    (hf : ∀ m, B (m+1) = B m - Discrete.curl dx dy dz (E m))
    (ha : ∀ m, D (m+1) = D m + Discrete.curl dx dy dz (H m) - J m)
    (n p : ℕ) {h C T : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ C) (ht : n * h ≤ T)
    (herr : ∀ m < n, ‖q (m+1) - q m + Discrete.divergence dx dy dz (J m)‖ ≤ C * h^(p+1)) :
    ‖Discrete.divergence dx dy dz (D n) - q n‖ ≤
      ‖Discrete.divergence dx dy dz (D 0) - q 0‖ + T * C * h^p := by
  rw [(discrete_transport dx dy dz hxy hyz hzx B D E H J q hf ha n).2]
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl ?_
  let d (m : ℕ) := q (m+1) - q m + Discrete.divergence dx dy dz (J m)
  calc
    ‖∑ m ∈ Finset.range n, d m‖ ≤ ∑ _m ∈ Finset.range n, C * h^(p+1) :=
      norm_sum_le_of_le _ fun m hm => herr m (Finset.mem_range.mp hm)
    _ = (n * h) * C * h^p := by simp [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hc) (pow_nonneg hh _)

end Discrete

end PhyslibElectromagnetism.Curved.Slice
