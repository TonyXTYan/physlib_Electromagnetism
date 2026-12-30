/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.CapProfiles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Curl of the regular electric potential on the polar disks

The twist X dY − Y dX has two nonzero components. Differentiating
both, including the derivatives of the coordinate factors, recovers
the axial flux even at the centre X = Y = 0. The only denominators
used here are Σ and the simple-horizon factor h − M.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "X₂" => (Sum.inr 1 : Idx)
local notation "Y₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

namespace HorizonField

private theorem components (v p : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    field (fun z i => (if i = V₀ then v z else 0) + p z * twist (z X₂) (z Y₃) i) x =
      skew (-∂_ U₁ v x)
        (∂_ V₀ (fun z => p z * -z Y₃) x - ∂_ X₂ v x)
        (∂_ V₀ (fun z => p z * z X₂) x - ∂_ Y₃ v x)
        (∂_ U₁ (fun z => p z * -z Y₃) x)
        (∂_ U₁ (fun z => p z * z X₂) x)
        (∂_ X₂ (fun z => p z * z X₂) x - ∂_ Y₃ (fun z => p z * -z Y₃) x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [field, curl, skew, twist, deriv_const_at]

private theorem sq (i : Idx) {f : SpaceTime 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    ∂_ i (fun z => f z ^ 2) x = 2 * f x * ∂_ i f x := by
  simp only [pow_two, deriv_mul_at i hf hf]
  ring

set_option maxHeartbeats 3500000 in
/-- The disk potential gives the electric and magnetic cap profiles
throughout the regular polar patch of either simple horizon. -/
theorem cap_curl (H : Simple M a Q h) (hx : diskValid a h x) :
    field (diskGauge M a Q h) x = disc M a h x (eCap a Q h x) (bCap a Q h x) := by
  have hd := H.slope
  have hs := hx.2
  unfold axisScale heightSq diskSq radius offset at hs
  unfold diskGauge
  rw [components]
  unfold disc cap eCap bCap axisScale heightSq diskSq radius offset
  congr 1 <;> simp (disch := first | assumption | exact mul_ne_zero hd hs | fun_prop) only
    [div_mul_eq_mul_div, deriv_div_at, deriv_mul_at, deriv_add_at, deriv_sub_at,
      deriv_neg_at, sq, deriv_const_at, deriv_apply_self]
  all_goals
    simp
    field_simp
    ring

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
