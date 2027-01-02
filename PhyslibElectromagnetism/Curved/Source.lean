/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.EinsteinMaxwell
public import PhyslibElectromagnetism.Curved.Hilbert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The variational source of Reissner–Nordström curvature

Verify both variations on the very same field. The metric variation
is local with the potential fixed. Only the electromagnetic action is
varied here. The Einstein tensor is computed from the metric by Physlib.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved

open SpaceTime
open scoped SpaceTime

/-- The two-form tested by `actionChange` really is the exterior derivative
of the perturbed potential, wherever both potentials are differentiable. -/
theorem perturbed {A : SpaceTime 3 → Form} {u : SpaceTime 3 → ℝ}
    {x : SpaceTime 3} (hA : ∀ i, DifferentiableAt ℝ (fun y => A y i) x)
    (hu : DifferentiableAt ℝ u x) (j : Idx) (s : ℝ) :
    field (fun y b => A y b + if b = j then s * u y else 0) x =
      fun a b => field A x a b + s * wedge j (fun i => ∂_ i u x) a b := by
  have he (a b : Idx) :
      ∂_ a (fun y => A y b + if b = j then s * u y else 0) x =
      ∂_ a (fun y => A y b) x + s * (if b = j then ∂_ a u x else 0) := by
    by_cases h : b = j
    · simp only [h, ite_true, deriv_add_at a (hA j) (hu.const_mul s), deriv_const_mul_at a s hu]
    · simp [h]
  funext i k
  simp only [field, wedge, curl, he]
  ring

namespace Radial
open GeneralRelativity.Metrics.Spherical
variable {S : StaticSphericalMetric} {x : SpaceTime 3}

private theorem inv_pair (hx : x ∈ regular S) :
    Matrix.of (gComp S x) * Matrix.of (ginvComp S x) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact sum_gComp_mul_ginvComp S x hx i j

private theorem sign (hx : x ∈ regular S) :
    (Matrix.of (ginvComp S x)).det < 0 ∧ measureFactor (ginvComp S x) = weight x := by
  have hw : 0 < weight x := mul_pos (sq_pos_of_ne_zero hx.1) (abs_pos.mpr hx.2.2)
  rw [volume hx] at hw
  have hneg := neg_pos.mp (Real.sqrt_pos.mp hw)
  have hd : (Matrix.of (ginvComp S x)).det = ((Matrix.of (gComp S x)).det)⁻¹ := by
    rw [← Matrix.inv_eq_right_inv (inv_pair hx), Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  unfold measureFactor
  rw [hd, ← inv_neg, Real.sqrt_inv, inv_inv, volume hx]
  exact ⟨inv_lt_zero.mpr hneg, rfl⟩

/-- For any regular point of Reissner–Nordström and any vector v the
directional derivative of the Maxwell density along δgⁱʲ = vⁱvʲ is
−√(−g) Gᵢⱼ vⁱvʲ/(16π). This computes the source without postulating T. -/
theorem metric_variation (M Q : ℝ) (hx : x ∈ regular (reissnerNordstrom M Q)) (v : Form) :
    let S := reissnerNordstrom M Q
    HasDerivAt (fun s : ℝ =>
      let B := fun i j => ginvComp S x i j + s * (v i * v j)
      lagrangian (measureFactor B) B (field (potential Q) x) 0)
      (-weight x / (16 * Real.pi) * quadratic v ((toCoordinateMetric S).einsteinComp x)) 0 := by
  let S := reissnerNordstrom M Q
  let F := field (potential Q) x
  have hg : covariant (ginvComp S x) = gComp S x := by
    funext i j
    unfold covariant
    rw [Matrix.inv_eq_left_inv (inv_pair hx)]
    rfl
  have hs := hilbert_stress (ginvComp S x) F v (sign hx).1 (field_skew _ _)
  rw [(sign hx).2, hg] at hs
  let T := stress (gComp S x) (ginvComp S x) F
  have he : quadratic v ((toCoordinateMetric S).einsteinComp x) =
      8 * Real.pi * quadratic v T := by
    unfold quadratic
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hj : (toCoordinateMetric S).einsteinComp x i j = 8 * Real.pi * T i j := by
      simpa only [zero_mul, add_zero] using ((einstein_maxwell M Q).2 x hx).2.2 i j
    rw [hj]
    ring
  dsimp only
  rw [he, show -weight x / (16 * Real.pi) * (8 * Real.pi * quadratic v T) =
    -weight x / 2 * quadratic v T by field_simp; ring]
  exact hs

end Radial
end PhyslibElectromagnetism.Curved
