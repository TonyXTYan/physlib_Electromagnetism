/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonHodge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse metric and complementary density at the horizon

Raising the two indices in the lowering identity recovers the
electromagnetic flux. The complementary density of a closed two-form
is divergence-free by magnetic Gauss and Faraday.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

namespace HorizonField

/-- Forget matrix operations and keep the components. -/
def entries (B : Matrix Idx Idx ℝ) : Tensor := fun i j => B i j

/-- The actual inverse of the extended covariant metric matrix. -/
def inverse (M a h : ℝ) (x : SpaceTime 3) : Tensor := entries (Matrix.of (bridge M a h x))⁻¹

private theorem asMatrix (B F : Tensor) : Matrix.of (raise B F) =
    Matrix.of B * Matrix.of F * (Matrix.of B).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul, raise]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Raising both indices with the inverse matrix cancels lowering
both indices with any nonsingular metric. -/
theorem undo (B F : Tensor) (h : (Matrix.of B).det ≠ 0) :
    raise (entries (Matrix.of B)⁻¹) (raise B F) = F := by
  suffices Matrix.of (raise (entries (Matrix.of B)⁻¹) (raise B F)) = Matrix.of F from
    congrArg (fun A : Matrix Idx Idx ℝ => fun i j => A i j) this
  have inv := Matrix.nonsing_inv_mul (Matrix.of B) (isUnit_iff_ne_zero.mpr h)
  rw [asMatrix, asMatrix]
  rw [show Matrix.of (entries (Matrix.of B)⁻¹) = (Matrix.of B)⁻¹ from Matrix.ext fun _ _ => rfl]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, inv, Matrix.transpose_one, Matrix.mul_one]

/-- Signed flux for the two physical profiles. -/
theorem recover (H : Simple M a Q h) (hx : valid a h x) (f b : ℝ) (i j : Idx) :
    (h^2+a^2)/(h-M)*scale a h x * raise (inverse M a h x) (form M a h x f b) i j =
      complement (form M a h x b (-f)) i j := by
  have e := congrFun (congrFun (undo _ (complement (form M a h x b (-f)))
    (nonsingular H hx).ne) i) j
  refine Eq.trans ?_ e
  unfold inverse
  conv_rhs => rw [raise]
  conv_lhs => rw [raise]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [lower H hx]
    ring

/-- Closed two-forms give conserved complementary densities in the
coordinate orientation. -/
theorem conserved {F : SpaceTime 3 → Tensor} (hs : ∀ y i j, F y i j = -F y j i)
    (hc : closed F x) (j : Idx) :
    divergence (fun y => complement (F y)) x j = 0 := by
  have h (y : SpaceTime 3) (i k : Idx) : complement (F y) i k = -complement (F y) k i := by
    fin_cases i <;> fin_cases k <;> simp [complement, Slice.space, Slice.time]
  rcases j with t | i
  · rw [Subsingleton.elim t 0, Slice.time_component h]
    exact neg_eq_zero.mpr (Slice.magnetic_gauss hc)
  · have ha : Slice.axial (fun y => complement (F y)) = fun k y => -Slice.electric F k y := by
      funext k y
      fin_cases k <;> exact hs y _ _
    rw [Slice.space_component h, ha]
    change ∂_ Slice.time (Slice.axial F i) x - _ = _
    rw [Slice.faraday hs hc, Slice.curl3, Slice.curl3, deriv_neg_at, deriv_neg_at]
    ring

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
