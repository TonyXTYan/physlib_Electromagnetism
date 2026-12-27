/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Edge voltages, face fluxes and dielectric averages

Use real instantaneous fields in a stationary right-handed SI coordinate
system. Integrate a tangential electric field along an oriented edge or a
normal magnetic induction over a rectangular face. Lengths in metres give
volts and webers respectively. The interpolation assumptions apply within
a smooth region. Across a dielectric boundary the energy identity below
uses a common tangential electric field.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Geometry

/-- An affine field component in V/m integrates exactly by its midpoint
value times the oriented edge length. The algebra also allows reversal. -/
theorem edge_voltage (a b u v : ℝ) :
    (∫ x in u..v, a + b*x) = (v-u)*(a + b*((u+v)/2)) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun x : ℝ => b*x) from continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- On a face oriented by +x followed by +y, assume a bilinear normal
induction in tesla. Multiplying the centre value by the oriented area
gives the exact magnetic flux. -/
theorem face_flux (a b c d u v r s : ℝ) :
    (∫ x in u..v, ∫ y in r..s, (a+b*x) + (c+d*x)*y) =
      (v-u)*(s-r)*(a+b*((u+v)/2)+(c+d*((u+v)/2))*((r+s)/2)) := by
  have h : (fun x : ℝ => ∫ y in r..s, (a+b*x) + (c+d*x)*y) =
      fun x => (s-r)*((a+c*((r+s)/2))+(b+d*((r+s)/2))*x) := by
    funext x
    rw [edge_voltage]
    ring
  rw [h, intervalIntegral.integral_const_mul, edge_voltage]
  ring

/-- An air and dielectric dual volume with material fraction f in [0,1]
and positive relative permittivity ε. If the tangential E in V/m is
uniform, the positive arithmetic mixture stores exactly the sum of the
two energies. V is the total volume in m³ and ε₀ the vacuum permittivity. -/
theorem tangential_energy (f ε E V ε₀ : ℝ)
    (hf : 0 ≤ f) (hl : f ≤ 1) (he : 0 < ε) :
    0 < 1+(ε-1)*f ∧
    ε₀*(1+(ε-1)*f)*E^2*V/2 =
      ε₀*E^2*((1-f)*V)/2 + ε₀*ε*E^2*(f*V)/2 := by
  constructor
  · by_cases h : f = 0
    · simp [h]
    · have hp := lt_of_le_of_ne hf (Ne.symm h)
      rw [show 1+(ε-1)*f = (1-f)+ε*f by ring]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hl) (mul_pos he hp)
  · ring

end PhyslibElectromagnetism.Geometry
