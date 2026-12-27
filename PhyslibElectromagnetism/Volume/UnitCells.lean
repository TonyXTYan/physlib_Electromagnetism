/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Geometric references for periodic resonator cells

SI with right-handed Cartesian axes. In metres, take a wire along x,
a planar split ring normal to y and a pair of perforated sheets normal
to z. The formulas concern ideal continuous geometry and a prescribed
current. They give neither an effective medium law nor a resonance fit.
-/

@[expose] public section

namespace PhyslibElectromagnetism.UnitCells

open Real

/-- The y-directed dipole moment in A m² of a thin loop in the xz plane
is I/2 times the integral of z dx − x dz. Assume constant signed current I
on x = R sin θ, z = R cos θ from α to 2π−α and a straight return across
the gap at z = R cos α. Physically R > 0 and 0 ≤ α < π/2. The chord is
an idealisation of the displacement-current return. -/
theorem split_ring_moment (R α I : ℝ) :
    I/2 * ((∫ θ in α..(2*π-α),
      (R*cos θ)*(R*cos θ)-(R*sin θ)*(-R*sin θ)) +
      (∫ _x in (-R*sin α)..(R*sin α), R*cos α)) =
    I*R^2*(π-α+sin α*cos α) := by
  have h : (fun θ : ℝ => (R*cos θ)*(R*cos θ)-(R*sin θ)*(-R*sin θ)) =
      fun _ => R^2 := by
    funext θ
    calc
      _ = R^2*(sin θ^2 + cos θ^2) := by ring
      _ = R^2 := by rw [sin_sq_add_cos_sq, mul_one]
  rw [h, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- A straight wire of radius R spanning a cell in x has volume fraction
πR²/(pᵧ p_z), independent of the length represented along its axis.
Use non-overlapping cylinders and positive periods in metres. -/
theorem wire_fraction (R x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    π*R^2*x/(x*y*z) = π*R^2/(y*z) := by
  field_simp

/-- Partition of the sample volume for two perforated films. Each period
x by y has one aperture w by h per film. t is each film thickness and
s the continuous spacer thickness. The terms are metal, spacer and air.
Interpret as fractions for 0 < w < x and 0 < h < y. -/
theorem fishnet_partition (x y w h t s : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < 2*t+s) :
    2*t*(x*y-w*h)/(x*y*(2*t+s)) + s/(2*t+s) + 2*t*w*h/(x*y*(2*t+s)) = 1 := by
  field_simp
  ring

end PhyslibElectromagnetism.UnitCells
