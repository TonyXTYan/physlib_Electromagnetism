/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Evolution
import Mathlib.Tactic.Ring

/-!
# Hodge dual and the sourced Maxwell equation

Use the orientation (t,x¹,x²,x³). The inverse metric and the volume
factor enter through the contravariant field density. Its complementary
pairs give the covariant two-form ⋆F. Read d⋆F on the four oriented
coordinate triples complementary to a single index.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved
open SpaceTime Slice
open scoped SpaceTime

/-- Complement ordered pairs using ε₀₁₂₃ = +1. The input is an
antisymmetric contravariant density, the output a covariant two-form. -/
def complement (H : Tensor) : Tensor
  | .inl _, .inl _ => 0
  | .inl _, .inr i => H (space (i+1)) (space (i+2))
  | .inr i, .inl _ => -H (space (i+1)) (space (i+2))
  | .inr i, .inr j => if j = i+1 then H time (space (i+2))
    else if i = j+1 then -H time (space (j+2)) else 0

/-- Lorentzian Hodge star on two-forms in the chosen orientation,
with w = √(−det g) and inverse metric gi. -/
def dual (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Tensor := complement (flux w gi F x)

/-- Components of dP in the basis ι_{∂ᵢ}(dt ∧ dx¹ ∧ dx² ∧ dx³).
For instance the first two entries are (dP)₁₂₃ and −(dP)₀₂₃. -/
def exterior (P : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Form
  | .inl _ => div3 (axial P) x
  | .inr i => -(∂_ time (axial P i) x + curl3 (electric P) i x)

private theorem faces (H : SpaceTime 3 → Tensor) :
    axial (fun x => complement (H x)) = displacement H := by
  funext i x
  fin_cases i <;> rfl

private theorem edges (H : SpaceTime 3 → Tensor) :
    curl3 (electric (fun x => complement (H x))) = -curl3 (axial H) := by
  funext i x
  change ∂_ (space (i+1)) (fun y => -(axial H (i+2) y)) x -
    ∂_ (space (i+2)) (fun y => -(axial H (i+1) y)) x = -(curl3 (axial H) i x)
  rw [deriv_neg_at, deriv_neg_at, curl3]
  ring

/-- In any oriented chart d⋆F is minus the first-index divergence of
the raised field density. No assumption of constant metric is used. -/
theorem exterior_dual (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (hs : ∀ y i j, F y i j = -F y j i) (x : SpaceTime 3) (j : Idx) :
    exterior (dual w gi F) x j = -divergence (flux w gi F) x j := by
  have h : ∀ y i j, flux w gi F y i j = -flux w gi F y j i := by
    intro y i k
    unfold flux
    rw [raise_skew _ _ (hs y) i k, mul_neg]
  rcases j with t | i
  · rw [Subsingleton.elim t 0, time_component h]
    change div3 (axial (fun y => complement (flux w gi F y))) x = - -_
    rw [faces, neg_neg]
  · change -(∂_ time (axial (fun y => complement (flux w gi F y)) i) x +
      curl3 (electric (fun y => complement (flux w gi F y))) i x) =
        -divergence (flux w gi F) x (space i)
    rw [faces, edges, space_component h]
    rfl

/-- The action equation in differential-form components, d⋆F = 4π ιⱼ vol. -/
theorem stationary_iff_exterior {U : Set (SpaceTime 3)} {w : SpaceTime 3 → ℝ}
    {gi F : SpaceTime 3 → Tensor} {J : SpaceTime 3 → Form} (h : RegularAction U w gi F J) :
    stationary U w gi F J ↔
      ∀ x ∈ U, ∀ j, exterior (dual w gi F) x j = 4 * Real.pi * w x * J x j := by
  simp only [stationary_iff h, exterior_dual w gi F h.skew, neg_eq_iff_eq_neg, neg_mul]

end PhyslibElectromagnetism.Curved
