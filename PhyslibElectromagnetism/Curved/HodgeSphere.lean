/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Dual
public import PhyslibElectromagnetism.Curved.Multipole
import Mathlib.Tactic.FinCases

/-!
# Electric and magnetic sectors on a static spherical metric

Use signature (−,+,+,+), orientation (t,r,θ,φ), Gaussian fields and
G = c = 1. The density form of the Hodge star in Dual turns d⋆F into
a divergence. Here we prove the converse component reduction, the
Lorentzian identity ⋆⋆F = −F and vacuum duality in the chart. No time
separation or field equations for the background metric are required.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)

variable {F : SpaceTime 3 → Tensor} {x : SpaceTime 3} {S : StaticSphericalMetric}

private theorem cyclic {A : Idx → Idx → Idx → ℝ}
    (h : ∀ i j k, A i j k = -A i k j)
    (f : ∀ i : Fin 3, A t₀ (.inr (i+1)) (.inr (i+2)) +
      A (.inr (i+1)) (.inr (i+2)) t₀ + A (.inr (i+2)) t₀ (.inr (i+1)) = 0)
    (g : A r₁ θ₂ φ₃ + A θ₂ φ₃ r₁ + A φ₃ r₁ θ₂ = 0) (i j k : Idx) :
    A i j k + A j k i + A k i j = 0 := by
  have rot {a b c : Idx} (ha : A a b c + A b c a + A c a b = 0) :
      A b c a + A c a b + A a b c = 0 := by linarith only [ha]
  have swap {a b c : Idx} (ha : A a b c + A b c a + A c a b = 0) :
      A a c b + A c b a + A b a c = 0 := by
    rw [h a c b, h c b a, h b a c]
    linarith only [ha]
  have rep (a b : Idx) : A a a b + A a b a + A b a a = 0 := by
    linarith only [h a a b, h b a a]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact rep _ _
    | exact rot (rep _ _)
    | exact rot (rot (rep _ _))
    | exact (f 0)
    | exact (rot (f 0))
    | exact (rot (rot (f 0)))
    | exact (swap (f 0))
    | exact (rot (swap (f 0)))
    | exact (rot (rot (swap (f 0))))
    | exact (f 1)
    | exact (rot (f 1))
    | exact (rot (rot (f 1)))
    | exact (swap (f 1))
    | exact (rot (swap (f 1)))
    | exact (rot (rot (swap (f 1))))
    | exact (f 2)
    | exact (rot (f 2))
    | exact (rot (rot (f 2)))
    | exact (swap (f 2))
    | exact (rot (swap (f 2)))
    | exact (rot (rot (swap (f 2))))
    | exact (g)
    | exact (rot (g))
    | exact (rot (rot (g)))
    | exact (swap (g))
    | exact (rot (swap (g)))
    | exact (rot (rot (swap (g))))

/-- The four oriented components tested by the exterior derivative
are equivalent to all ordered triples for an antisymmetric field. -/
theorem closed_iff (hs : ∀ y i j, F y i j = -F y j i) :
    closed F x ↔ ∀ j, exterior F x j = 0 := by
  constructor
  · intro h j
    rcases j with t | i
    · exact Slice.magnetic_gauss h
    · simp only [exterior, Slice.faraday hs h, neg_add_cancel, neg_zero]
  · intro h
    let A (i j k : Idx) := ∂_ i (fun z => F z j k) x
    have flip (i j k : Idx) : A i j k = -A i k j := by
      unfold A
      rw [show (fun z => F z j k) = fun z => -F z k j from funext fun z => hs z j k]
      exact deriv_neg_at _ _ _
    apply cyclic (A := A) flip
    · intro i
      have e := h (.inr i)
      rw [exterior, neg_eq_zero, Slice.curl3] at e
      rw [flip _ t₀, add_assoc, ← sub_eq_add_neg]
      exact e
    · have e := h t₀
      rw [exterior, Slice.div3, Fin.sum_univ_three] at e
      exact e

/-- A vacuum solution at an event with skew components everywhere.
We retain differentiability of both the field and its density for
use in linear combinations. -/
structure Vacuum (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Prop where
  skew : ∀ y i j, F y i j = -F y j i
  diff : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x
  diffFlux : ∀ i j, DifferentiableAt ℝ
    (fun y => flux Radial.weight (ginvComp S) F y i j) x
  bianchi : closed F x
  maxwell : ∀ j, divergence (flux Radial.weight (ginvComp S) F) x j = 0

/-- Double raising in the diagonal spherical metric. -/
theorem raised (S : StaticSphericalMetric) (F : Tensor) (i j : Idx) :
    raise (ginvComp S x) F i j = ginvComp S x i i * ginvComp S x j j * F i j := by
  unfold raise
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · intro k _ hk
    rw [ginvComp_off S x hk.symm, mul_zero, zero_mul]
  · simp
  · intro k _ hk
    simp [ginvComp_off S x hk.symm]
  · simp

/-- The Hodge dual for a static spherical metric. -/
def star (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor) :=
  dual Radial.weight (ginvComp S) F

/-- The Hodge dual is skew by construction. -/
theorem star_skew (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) : star S F x i j = -star S F x j i := by
  fin_cases i <;> fin_cases j <;> simp [star, dual, complement]

/-- Multiplying by the volume and raising both indices of the dual
complements the original field with the Lorentzian minus sign. -/
theorem flux_star (F : SpaceTime 3 → Tensor)
    (hx : x ∈ regular S) (i j : Idx) :
    flux Radial.weight (ginvComp S) (star S F) x i j = -complement (F x) i j := by
  have hr := hx.1
  have hf := hx.2.1
  have hp := hx.2.2
  fin_cases i <;> fin_cases j <;>
    simp [star, dual, complement, flux, raised, Slice.time, Slice.space, Radial.weight] <;>
    field_simp <;> simp [sq_abs]

/-- Applying the Lorentzian star twice negates any skew field. -/
theorem star_star (hs : ∀ y i j, F y i j = -F y j i)
    (hx : x ∈ regular S) (i j : Idx) : star S (star S F) x i j = -F x i j := by
  have e (a : Idx) : F x a a = 0 := by linarith only [hs x a a]
  change complement (flux Radial.weight (ginvComp S) (star S F) x) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [complement, flux_star F hx, Slice.time, Slice.space, e]
  all_goals exact hs x _ _

private theorem diff_complement {H : SpaceTime 3 → Tensor}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) (i j : Idx) :
    DifferentiableAt ℝ (fun y => complement (H y) i j) x := by
  rcases i with a | i <;> rcases j with b | j
  all_goals simp only [complement]
  all_goals try split_ifs
  all_goals first | exact differentiableAt_const _ | exact h _ _ | exact (h _ _).neg

/-- Both vacuum laws and the needed regularity pass to the dual.
Regularity of the metric function is used only to stay on the chart
in a neighbourhood of the observation point. -/
theorem Vacuum.star (h : Vacuum S F x) (hx : x ∈ regular S)
    (hf : ContinuousAt S.metricFn (radius x)) :
    Vacuum S (SphericalWave.star S F) x := by
  have nh := eventually_regular S hx hf
  refine ⟨star_skew S F, diff_complement h.diffFlux, ?_, ?_, ?_⟩
  · intro i j
    exact (diff_complement h.diff i j).neg.congr_of_eventuallyEq
      (nh.mono fun y hy => flux_star F hy i j)
  · apply (closed_iff (star_skew S F)).mpr
    intro j
    rw [SphericalWave.star, exterior_dual _ _ _ h.skew, h.maxwell, neg_zero]
  · intro j
    let G := SphericalWave.star S F
    rw [← neg_eq_zero, ← exterior_dual _ _ G (star_skew S F)]
    have he (i p q : Idx) :
        ∂_ i (fun y => dual Radial.weight (ginvComp S) G y p q) x =
        -∂_ i (fun y => F y p q) x :=
      (deriv_congr_nhds i (nh.mono fun _ hy => star_star h.skew hy p q)).trans
        (deriv_neg_at _ _ _)
    apply (closed_iff (star_skew S G)).mp _ j
    intro i p q
    unfold SphericalWave.star
    rw [he, he, he]
    linarith only [h.bianchi i p q]

end PhyslibElectromagnetism.Curved.SphericalWave
