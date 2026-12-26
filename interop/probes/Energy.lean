/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Electromagnetism.Dynamics.Basic
import OAI.Analysis.VlasovMaxwell.Flow.ExtendedLorentz

/-!
# A free-space energy flux bound

The RVM estimate uses fields of equal dimension. Pair the electric field with
the magnetic flux density multiplied by the speed of light from Physlib.
-/

namespace PhyslibElectromagnetism.Interop

open Electromagnetism OAI.RVM

/-- At a point in free space, the magnitude of the Poynting vector is at most
the speed of light times the electromagnetic energy density. In SI both sides
are in W/m². The cross product uses RVM's right-handed coordinates.
Only positive permittivity and permeability are needed. The fields are arbitrary,
including zero, and need no regularity or field equations. -/
theorem poynting_norm_le_speed_mul_energy (F : FreeSpace) (E B : Vec) :
    ‖cross E B‖ / F.μ₀ ≤
      (F.c : ℝ) * (F.ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / F.μ₀) / 2 := by
  have hcross : cross E ((F.c : ℝ) • B) = (F.c : ℝ) • cross E B := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have h := poynting_norm_le_energy E ((F.c : ℝ) • B)
  rw [hcross, norm_smul, norm_smul, Real.norm_eq_abs, F.c_abs, mul_pow] at h
  apply (div_le_iff₀ F.μ₀_pos).mpr
  apply le_of_mul_le_mul_left _ F.c.val_pos
  refine h.trans_eq ?_
  calc
    _ = (F.c : ℝ) ^ 2 * (F.ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / F.μ₀) / 2 * F.μ₀ := by
      rw [F.c_sq]
      field_simp [F.μ₀_ne_zero, F.ε₀_ne_zero]
    _ = _ := by ring

end PhyslibElectromagnetism.Interop
