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
# Two local potentials at a simple Kerr–Newman horizon

Take the curl of each regular potential directly in (V,U,u,φ).
All differentiation is at the given point. Only the simple-root
factor and the ring denominator are cancelled. The magnetic
potential is local to the latitude chart.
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

/-- Local potential for the dual two-form, in the signed orientation. -/
def magneticGauge (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  let r := radius h x
  if i = V₀ then Q*a*x U₁*(r+h)*x Z₂/((h-M)*scale a h x)
  else if i = P₃ then Q*(r^2+a^2)*x Z₂/scale a h x else 0

private theorem components (v p : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    field (fun z i => if i = V₀ then v z else if i = P₃ then p z else 0) x =
    skew (-∂_ U₁ v x) (-∂_ Z₂ v x) (∂_ V₀ p x - ∂_ P₃ v x)
      0 (∂_ U₁ p x) (∂_ Z₂ p x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [field, curl, skew, deriv_const_at]

private theorem sq (i : Idx) {f : SpaceTime 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    ∂_ i (fun z => f z ^ 2) x = 2 * f x * ∂_ i f x := by
  simp only [pow_two, deriv_mul_at i hf hf]
  ring

set_option maxHeartbeats 2500000 in
/-- The electric potential has the required principal profiles. -/
theorem electric_curl (H : Simple M a Q h) (hx : valid a h x) :
    field (gaugeField M a Q h) x = form M a h x
      (electric a Q (radius h x) (x Z₂)) (magnetic a Q (radius h x) (x Z₂)) := by
  have hd := H.slope
  have hs := hx.1
  unfold scale sigma radius offset at hs
  unfold gaugeField
  dsimp only
  rw [components]
  unfold form shape electric magnetic scale sigma radius offset
  congr 1 <;> simp (disch := first | assumption | exact mul_ne_zero hd hs | fun_prop) only
    [deriv_div_at, deriv_mul_at, deriv_add_at, deriv_sub_at, sq, deriv_const_at, deriv_apply_self]
  all_goals
    simp
    field_simp
    ring

set_option maxHeartbeats 2500000 in
/-- The magnetic potential has the required principal profiles. -/
theorem magnetic_curl (H : Simple M a Q h) (hx : valid a h x) :
    field (magneticGauge M a Q h) x = form M a h x
      (magnetic a Q (radius h x) (x Z₂)) (-electric a Q (radius h x) (x Z₂)) := by
  have hd := H.slope
  have hs := hx.1
  unfold scale sigma radius offset at hs
  unfold magneticGauge
  dsimp only
  rw [components]
  unfold form shape electric magnetic scale sigma radius offset
  congr 1 <;> simp (disch := first | assumption | exact mul_ne_zero hd hs | fun_prop) only
    [deriv_div_at, deriv_mul_at, deriv_add_at, deriv_sub_at, sq, deriv_const_at, deriv_apply_self]
  all_goals
    simp
    field_simp
    ring

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
