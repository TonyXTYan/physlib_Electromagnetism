/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Ingoing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Electromagnetic source in advanced coordinates

Take A = −Qr/Σ (dv − a(1−u²)dψ), a regular gauge on both horizons.
Its exterior derivative has the same component functions as in the
Boyer–Lindquist chart. Raising both indices with the new inverse metric
gives the same density even at Δ = 0. Lower the mixed stress with the
new metric to obtain the extra radial components.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Ingoing
open SpaceTime GeneralRelativity Rotating
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}


private theorem simplify_raise (S D Y B a f b : ℝ) (hS : S ≠ 0)
    (hy : Y ≠ 0) (he : S = B - a^2*Y) :
    (fun i j => S * raise
      (frame (a^2*Y/S) (B/S) (a/S) (D/S) (a/S) (Y/S) (1/(S*Y)))
      (Rotating.mixed f (a*b) (-a*Y*f) (-B*b)) i j) =
      Rotating.mixed (-B*f) (-a*Y*b) (-a*f) (-b) := by
  funext i j
  simp only [raise, sum4]
  simp [Rotating.mixed, entries]
  fin_cases i <;> fin_cases j <;> simp [frame, hS] <;> field_simp
  all_goals rw [he]
  all_goals ring

/-- Raising the advanced two-form gives the mass-independent density.
The comparison chart at M = 0 is regular on the whole advanced domain. -/
theorem flux_eq (M Q : ℝ) (hx : regular a x) :
    flux (weight a) (inverse M a Q) (field (potential a Q)) x =
      flux (weight a) (Rotating.inverse 0 a Q) (field (potential a Q)) x := by
  rw [density (reference hx Q)]
  unfold flux
  rw [field_eq Q hx.1]
  exact simplify_raise (weight a x) (delta M a Q (x R₁)) (1-x U₂^2) (x R₁^2+a^2) a _ _
    hx.1 hx.2 (by unfold weight sigma; ring)

/-- Both vacuum Maxwell equations through the coordinate horizons.
Equality of densities on a neighbourhood justifies differentiation. -/
theorem maxwell (M Q : ℝ) (hx : regular a x) :
    closed (field (potential a Q)) x ∧
    ∀ j, divergence (flux (weight a) (inverse M a Q) (field (potential a Q))) x j = 0 := by
  obtain ⟨hc, hd⟩ := Rotating.maxwell (reference hx Q)
  refine ⟨hc, fun j => Eq.trans ?_ (hd j)⟩
  exact Finset.sum_congr rfl fun i _ => deriv_congr_nhds i ((nearby hx).mono fun _ hz =>
    congrFun (congrFun (flux_eq M Q hz) i) j)

private theorem reverse_product (M Q : ℝ) (hx : regular a x) (i j : Idx) :
    (∑ k, inverse M a Q x i k * metric M a Q x k j) = if i = j then 1 else 0 := by
  rw [show (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) by
    simp only [eq_comm (a := i) (b := j)], ← product M Q hx]
  exact Finset.sum_congr rfl fun k _ => by
    rw [(symmetry M a Q x i k).2, (symmetry M a Q x k j).1, mul_comm]

set_option maxHeartbeats 1600000 in
/-- All source components from the stress tensor of dA, with no
curvature or horizon hypotheses. -/
theorem stress_eq (M Q : ℝ) (hx : regular a x) (i j : Idx) :
    8 * Real.pi * stress (metric M a Q x) (inverse M a Q x) (field (potential a Q) x) i j =
      source M a Q x i j := by
  apply mul_left_cancel₀ hx.1
  rw [← lower_mixed_stress _ _ _ _ (fun i j => (symmetry M a Q x i j).2)
    (product M Q hx) (reverse_product M Q hx)]
  change (∑ k, metric M a Q x i k *
      (2 * Curved.mixed (flux (weight a) (inverse M a Q) (field (potential a Q)) x)
        (field (potential a Q) x) k j)) = _
  rw [flux_eq M Q hx, density (reference hx Q), field_eq Q hx.1]
  simp_rw [mixed_profile, profile_norm Q hx.1]
  obtain ⟨hs, hy⟩ := hx
  rw [sum4]
  fin_cases i <;> fin_cases j <;>
    simp [metric, source, frame, shape, radius_identity] <;> field_simp <;> ring

end PhyslibElectromagnetism.Curved.Ingoing
