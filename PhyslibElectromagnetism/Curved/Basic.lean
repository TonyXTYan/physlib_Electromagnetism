/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Maxwell fields in a coordinate chart

Physlib's spacetime derivative acts on the four coordinate functions. The
Lorentzian metric used for contractions is supplied separately. In particular
the flat metric implicit in raising a Physlib special-relativistic potential
would give the wrong contraction here. We follow GRKit and EMKit's
`js/maxwell.js` with signature (−,+,+,+), G = c = 1 and Gaussian charge.
The covector has time component −Φ, so Fᵢ₀ = Eᵢ in an inertial frame.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Curved

open scoped SpaceTime

/-- Time followed by the three spatial coordinates, as in Physlib's chart API. -/
abbrev Idx := Fin 1 ⊕ Fin 3

/-- Four components in a coordinate basis. Index position is specified at each use. -/
abbrev Form := Idx → ℝ

/-- A two-index array in the same basis. -/
abbrev Tensor := Idx → Idx → ℝ

/-- Antisymmetrise the array of first derivatives, derivative index first. -/
def curl (dA : Tensor) (i j : Idx) : ℝ := dA i j - dA j i

/-- Exterior derivative of a covector potential in commuting coordinates. -/
def field (A : SpaceTime 3 → Form) (x : SpaceTime 3) : Tensor :=
  curl (fun i j => ∂_ i (fun y => A y j) x)

/-- Raise both indices using the contravariant metric components. -/
def raise (gi F : Tensor) (i j : Idx) : ℝ := ∑ a, ∑ b, gi i a * gi j b * F a b

/-- Contravariant field density for coordinate volume factor w = √(−det g). -/
def flux (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) : ℝ := w x * raise (gi x) (F x) i j

/-- Divergence on the first index of a contravariant tensor density. -/
def divergence (H : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) : ℝ :=
  ∑ i, ∂_ i (fun y => H y i j) x

/-- Homogeneous Maxwell equation dF = 0 in a chart. -/
def closed (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Prop :=
  ∀ i j k : Idx, ∂_ i (fun y => F y j k) x + ∂_ j (fun y => F y k i) x +
    ∂_ k (fun y => F y i j) x = 0

/-- Scalar contraction Fᵢⱼ Fⁱʲ. -/
def invariant (gi F : Tensor) : ℝ := ∑ i, ∑ j, F i j * raise gi F i j

/-- Covariant Maxwell stress–energy, with the Gaussian factor 1/(4π). -/
def stress (g gi F : Tensor) (i j : Idx) : ℝ :=
  ((∑ a, ∑ b, F i a * gi a b * F j b) - g i j * invariant gi F / 4) / (4 * Real.pi)

/-- Antisymmetry of the field of any potential. -/
theorem field_skew (A : SpaceTime 3 → Form) (x : SpaceTime 3) (i j : Idx) :
    field A x i j = -field A x j i := (neg_sub _ _).symm

/-- Raising both indices preserves antisymmetry. -/
theorem raise_skew (gi F : Tensor) (h : ∀ i j, F i j = -F j i) (i j : Idx) :
    raise gi F i j = -raise gi F j i := by
  unfold raise
  rw [Finset.sum_comm (f := fun a b => gi j a * gi i b * F a b), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [h a b, mul_comm (gi i a), mul_neg]

end PhyslibElectromagnetism.Curved
