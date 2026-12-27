/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two-sided Fresnel scattering in a fixed tangential basis

Take one propagating mode on each side of a planar interface with no sheet
sources. The normal points from side 1 to side 2. Use the same tangential E
basis for both directions. H is measured along the normal crossed with that
basis, so its signed ratio to E is +Y for forward and −Y for backward waves.
Y is a positive real admittance in siemens. For ordinary lossless isotropic
media it is cos θ / Z for TE and 1 / (Z cos θ) for TM with wave impedance
Z > 0, positive cosines and phase-matched tangential wavevectors. These are
inputs. Snell geometry, grazing incidence and evanescence are outside the model.

Incoming amplitudes a and b are either quadrature of the tangential electric
peak phasors in V/m at the interface. Add the results for both quadratures
and divide by two to obtain time-averaged normal power per area in W/m².
-/

@[expose] public section

namespace PhyslibElectromagnetism.Fresnel

/-- Outgoing tangential E on the first side for incident amplitudes a and b.
Swap the sides and incident amplitudes for the second outgoing wave. -/
noncomputable def outgoing (y₁ y₂ a b : ℝ) : ℝ :=
  ((y₁ - y₂) * a + 2 * y₂ * b) / (y₁ + y₂)

/-- With positive real admittances the two outgoing amplitudes are the unique
solution of the tangential E and H continuity equations, in that order. -/
theorem boundary_iff {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (a b c d : ℝ) :
    (a + c = d + b ∧ y₁ * (a - c) = y₂ * (d - b)) ↔
      (c = outgoing y₁ y₂ a b ∧ d = outgoing y₂ y₁ b a) := by
  have hs := (add_pos h₁ h₂).ne'
  have ht := (add_pos h₂ h₁).ne'
  unfold outgoing
  constructor
  · rintro ⟨he, hh⟩
    rw [eq_div_iff hs, eq_div_iff ht]
    constructor
    · linarith only [hh, congrArg (fun x => y₂ * x) he]
    · linarith only [hh, congrArg (fun x => y₁ * x) he]
  · rintro ⟨rfl, rfl⟩
    rw [add_comm y₂ y₁]
    constructor <;> field_simp <;> ring

/-- Lossless scattering conserves the total incoming normal power, including
interference between arbitrary simultaneous inputs, for positive admittances. -/
theorem power_balance {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (a b : ℝ) :
    y₁ * outgoing y₁ y₂ a b ^ 2 + y₂ * outgoing y₂ y₁ b a ^ 2 =
      y₁ * a ^ 2 + y₂ * b ^ 2 := by
  obtain ⟨he, hh⟩ := (boundary_iff h₁ h₂ a b _ _).mpr ⟨rfl, rfl⟩
  have hp := congrArg₂ (· * ·) he hh
  linarith only [hp]

/-- One unit incident from side 1 gives the usual tangential reflection
and transmission coefficients, with the same reflected basis for TE and TM. -/
theorem one_sided (y₁ y₂ : ℝ) :
    outgoing y₁ y₂ 1 0 = (y₁ - y₂) / (y₁ + y₂) ∧
    outgoing y₂ y₁ 0 1 = 2 * y₁ / (y₁ + y₂) := by
  simp [outgoing, add_comm y₂ y₁]

/-- Reflected and transmitted fractions sum to one. The squared transmitted
amplitude is weighted by the admittance ratio for positive admittances. -/
theorem fractions {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
    ((y₁ - y₂) / (y₁ + y₂)) ^ 2 +
      (y₂ / y₁) * (2 * y₁ / (y₁ + y₂)) ^ 2 = 1 := by
  have h := power_balance h₁ h₂ 1 0
  rw [(one_sided y₁ y₂).1, (one_sided y₁ y₂).2] at h
  apply mul_left_cancel₀ h₁.ne'
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h₁.ne']
  simpa using h

/-- A shared admittance scale cancels. Air to glass at normal incidence
with admittance ratio 3/2 gives negative reflected tangential E. -/
theorem air_glass {y : ℝ} (hy : 0 < y) :
    outgoing y (3*y/2) 1 0 = -1/5 ∧ outgoing (3*y/2) y 0 1 = 4/5 := by
  rw [(one_sided y (3*y/2)).1, (one_sided y (3*y/2)).2]
  have h : 0 < y + 3*y/2 := by linarith
  constructor <;> field_simp <;> ring

end PhyslibElectromagnetism.Fresnel
