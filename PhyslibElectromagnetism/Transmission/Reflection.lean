/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Power at a passive one-port

For a single-frequency travelling wave on a lossless line, measure current
towards the load, use exp(+iωt) phasors and take a positive real reference
impedance z. Z is the finite complex load impedance, also in ohms. The
amplitude and power ratios are dimensionless. No distributed loss, active
source at the load or complex reference impedance is modelled.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Transmission

/-- Reflected over incident voltage for finite load Z and real reference z.
The physical domain is z > 0 and Re Z ≥ 0. -/
noncomputable def reflection (Z : ℂ) (z : ℝ) : ℂ := (Z - z) / (Z + z)

variable {Z : ℂ} {z : ℝ}

/-- A passive load and a positive reference cannot cancel in the denominator. -/
theorem denominator_ne_zero (hZ : 0 ≤ Z.re) (hz : 0 < z) : Z + (z : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
  linarith

/-- With a positive real reference a passive load reflects no voltage exactly
when it is matched, including zero reactance. -/
theorem matched_iff (hZ : 0 ≤ Z.re) (hz : 0 < z) :
    reflection Z z = 0 ↔ Z = (z : ℂ) := by
  rw [reflection, div_eq_zero_iff, or_iff_left (denominator_ne_zero hZ hz), sub_eq_zero]

/-- For a passive load on a line of positive real impedance, the fraction
of incident power accepted equals 4 z Re Z / |Z + z|². -/
theorem accepted_power (hZ : 0 ≤ Z.re) (hz : 0 < z) :
    1 - ‖reflection Z z‖ ^ 2 = 4 * z * Z.re / ‖Z + z‖ ^ 2 := by
  have hd := pow_ne_zero 2 (norm_ne_zero_iff.mpr (denominator_ne_zero hZ hz))
  rw [reflection, Complex.norm_div, div_pow]
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd, one_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A finite passive load reflects at most the incident voltage magnitude. -/
theorem passive_bound (hZ : 0 ≤ Z.re) (hz : 0 < z) : ‖reflection Z z‖ ≤ 1 := by
  have h : 0 ≤ 1 - ‖reflection Z z‖ ^ 2 :=
    (accepted_power hZ hz).symm ▸ div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hz.le) hZ) (sq_nonneg _)
  nlinarith [sq_nonneg (‖reflection Z z‖ - 1)]

/-- For positive reference z, every finite purely reactive load (including
the short circuit) reflects all incident power. -/
theorem reactive (hZ : Z.re = 0) (hz : 0 < z) : ‖reflection Z z‖ = 1 := by
  have h := accepted_power hZ.ge hz
  rw [hZ, mul_zero, zero_div] at h
  nlinarith [norm_nonneg (reflection Z z)]

/-- A positive load resistance and reference give a positive standing-wave
minimum and a finite voltage standing wave ratio. The second form uses
accepted power and avoids subtracting nearly equal amplitudes. -/
theorem vswr (hZ : 0 < Z.re) (hz : 0 < z) :
    let g := ‖reflection Z z‖
    0 < 1 - g ∧ 1 ≤ (1 + g) / (1 - g) ∧
      (1 + g) / (1 - g) = (1 + g)^2 / (4 * z * Z.re / ‖Z + z‖^2) := by
  dsimp only
  have hd := norm_pos_iff.mpr (denominator_ne_zero hZ.le hz)
  have hp : 0 < 1 - ‖reflection Z z‖ ^ 2 := by
    rw [accepted_power hZ.le hz]
    exact div_pos (mul_pos (mul_pos (by norm_num) hz) hZ) (pow_pos hd 2)
  have hm : 0 < 1 - ‖reflection Z z‖ := by nlinarith [sq_nonneg (‖reflection Z z‖ - 1)]
  refine ⟨hm, (le_div_iff₀ hm).mpr ?_, ?_⟩
  · linarith [norm_nonneg (reflection Z z)]
  · rw [← accepted_power hZ.le hz, div_eq_div_iff hm.ne' hp.ne']
    ring

end PhyslibElectromagnetism.Transmission
