/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Three-wave power exchange and singly resonant threshold

Assume collinear forward carriers exp(i(kz − ωt)) in a transparent medium,
z in metres and complex envelopes in √W. The lower modes A,B have frequency
fractions w and 1−w of the sum mode C. For physical positive frequencies
0 < w < 1. The local complex coupling g in 1/(m √W) may include mismatch
and a signed nonlinear domain. Only the derivatives at a smooth point are
needed. These identities omit diffraction, linear losses and group delay.
-/

@[expose] public section

namespace PhyslibElectromagnetism.ThreeWave

open scoped ComplexConjugate
open Complex (I)

/-- A real phase rate a in rad/m drops out of d|A|²/dz. The remaining
complex drive S is in √W/m and w is its dimensionless frequency weight. -/
theorem power_rate (A : ℝ → ℂ) (z w a : ℝ) (S : ℂ)
    (h : HasDerivAt A (I * (a * A z + w * S)) z) :
    HasDerivAt (fun t => ‖A t‖ ^ 2) (-2*w*(S * conj (A z)).im) z := by
  apply h.norm_sq.congr_deriv
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.conj_im, Complex.conj_re,
    Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- The two independent Manley–Rowe combinations and total power have
zero derivative under the depleted three-wave envelope equations. Division
by the corresponding lower carrier photon energy gives photon flux sums. -/
theorem manley_rowe (A B C : ℝ → ℂ) (z w : ℝ) (g : ℂ)
    (ha : HasDerivAt A (I * (w * (conj (g * B z) * C z))) z)
    (hb : HasDerivAt B (I * (((1-w : ℝ) : ℂ) * (conj (g * A z) * C z))) z)
    (hc : HasDerivAt C (I * (g * A z * B z)) z) :
    HasDerivAt (fun t => ‖A t‖^2 + w * ‖C t‖^2) 0 z ∧
    HasDerivAt (fun t => ‖B t‖^2 + (1-w) * ‖C t‖^2) 0 z ∧
    HasDerivAt (fun t => ‖A t‖^2 + ‖B t‖^2 + ‖C t‖^2) 0 z := by
  have a := power_rate A z w 0 (conj (g * B z) * C z) (by simpa using ha)
  have b := power_rate B z (1-w) 0 (conj (g * A z) * C z) (by simpa using hb)
  have c := power_rate C z 1 0 (g * A z * B z) (by simpa using hc)
  have h₁ : conj (g * B z) * C z * conj (A z) = conj (g * A z * B z * conj (C z)) := by
    simp only [map_mul, starRingEnd_self_apply]; ring
  have h₂ : conj (g * A z) * C z * conj (B z) = conj (g * A z * B z * conj (C z)) := by
    simp only [map_mul, starRingEnd_self_apply]; ring
  rw [h₁, Complex.conj_im] at a
  rw [h₂, Complex.conj_im] at b
  exact ⟨(a.add (c.const_mul w)).congr_deriv (by ring),
    (b.add (c.const_mul (1-w))).congr_deriv (by ring),
    ((a.add b).add c).congr_deriv (by ring)⟩

open Real

/-- In a matched undepleted pump with constant real gain rate g in m⁻¹,
the real signal and rescaled imaginary idler start at (1,0) and solve
the linearised amplifier equations. Signal power gain is cosh²(gz). -/
theorem amplifier (g z : ℝ) :
    cosh (g*0) = 1 ∧ sinh (g*0) = 0 ∧
    HasDerivAt (fun t => cosh (g*t)) (g*sinh (g*z)) z ∧
    HasDerivAt (fun t => sinh (g*t)) (g*cosh (g*z)) z := by
  have h := (hasDerivAt_id' z).const_mul g
  exact ⟨by simp, by simp, h.cosh.congr_deriv (by ring), h.sinh.congr_deriv (by ring)⟩

/-- Integrated matched gain at oscillation threshold. The ring returns
fraction R of signal power per pass. The idler is discarded each time. -/
noncomputable def threshold (R : ℝ) : ℝ := arsinh √((1-R)/R)

/-- With 0 < R < 1 the matched small-signal round-trip power gain at
threshold is exactly one. No finite-amplitude steady state is assumed. -/
theorem threshold_unity (R : ℝ) (hr : 0 < R) (hl : R < 1) :
    R * cosh (threshold R)^2 = 1 := by
  have h : 0 ≤ (1-R)/R := div_nonneg (sub_nonneg.mpr hl.le) hr.le
  rw [threshold, cosh_arsinh, sq_sqrt (by positivity), sq_sqrt h]
  field_simp
  ring

/-- With partial feedback the small-signal branch grows precisely when
the magnitude of the integrated gain exceeds the threshold. -/
theorem grows (R x : ℝ) (hr : 0 < R) (hl : R < 1) :
    1 < R * cosh x ^ 2 ↔ threshold R < |x| := by
  have hp : 0 ≤ threshold R := arsinh_nonneg_iff.mpr (sqrt_nonneg _)
  calc
    _ ↔ R * cosh (threshold R)^2 < R * cosh x^2 := by rw [threshold_unity R hr hl]
    _ ↔ cosh (threshold R)^2 < cosh x^2 := mul_lt_mul_iff_right₀ hr
    _ ↔ cosh (threshold R) < cosh x := sq_lt_sq₀ (cosh_pos _).le (cosh_pos _).le
    _ ↔ _ := by rw [cosh_lt_cosh, abs_of_nonneg hp]

end PhyslibElectromagnetism.ThreeWave
