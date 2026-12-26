/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Electromagnetism.Dynamics.Basic

/-!
# Impedance of free space

Physlib's `FreeSpace` contains positive permittivity and permeability and defines
the speed of light from them. These scalar identities use that same convention.
Identifying the impedance with the ratio of electric and magnetic field strengths
in a travelling wave requires a separate argument about the fields.
-/

namespace PhyslibElectromagnetism

open Electromagnetism

variable (F : FreeSpace)

/-- The vacuum impedance Z₀ = μ₀ c, in ohms when the inputs are in SI units. -/
noncomputable def vacuumImpedance : ℝ := F.μ₀ * (F.c : ℝ)

/-- Positive material constants in `FreeSpace` give a positive impedance. -/
theorem vacuumImpedance_pos : 0 < vacuumImpedance F :=
  mul_pos F.μ₀_pos F.c.val_pos

/-- The square of the vacuum impedance is μ₀ / ε₀. -/
theorem vacuumImpedance_sq : vacuumImpedance F ^ 2 = F.μ₀ / F.ε₀ := by
  rw [vacuumImpedance, mul_pow, F.c_sq]
  have := F.μ₀_ne_zero
  field_simp

/-- The alternative expression 1 / (ε₀ c) agrees with μ₀ c. -/
theorem vacuumImpedance_eq_one_div :
    vacuumImpedance F = 1 / (F.ε₀ * (F.c : ℝ)) := by
  apply (eq_div_iff (mul_ne_zero F.ε₀_ne_zero F.c.val_ne_zero)).mpr
  calc
    _ = (F.ε₀ * F.μ₀) * (F.c : ℝ) ^ 2 := by unfold vacuumImpedance; ring
    _ = 1 := by rw [F.c_sq, one_div, mul_inv_cancel₀ (mul_ne_zero F.ε₀_ne_zero F.μ₀_ne_zero)]

end PhyslibElectromagnetism
