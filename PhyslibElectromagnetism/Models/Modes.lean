/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bloch propagation and waveguide cutoff

Assume a periodic lossless reciprocal single-channel stack with a real
unit-determinant two-by-two transfer block. Its real half trace D gives
the phase equation cos θ = D for a propagating Bloch mode including
band edges. θ is the phase in radians per cell. In the guide results,
ω is angular frequency in rad/s, v the homogeneous bulk speed in m/s,
and β and κ the axial and cutoff wavenumbers in rad/m.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Modes

open Real

/-- Each real field component under a unit-determinant transfer block
obeys the same second-order recurrence, with coefficient twice the half trace. -/
theorem recurrence (a b c d x y : ℝ) (h : a*d - b*c = 1) :
    a*(a*x+b*y)+b*(c*x+d*y) = (a+d)*(a*x+b*y)-x ∧
    c*(a*x+b*y)+d*(c*x+d*y) = (a+d)*(c*x+d*y)-y := by
  constructor
  · linarith only [congrArg (fun z => z*x) h]
  · linarith only [congrArg (fun z => z*y) h]

/-- The Bloch phase equation admits a real solution precisely in the
closed pass interval. This is a criterion on D, independent of frequency units. -/
theorem real_phase (D : ℝ) : (∃ θ : ℝ, cos θ = D) ↔ -1 ≤ D ∧ D ≤ 1 := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨neg_one_le_cos θ, cos_le_one θ⟩
  · rintro ⟨lo, hi⟩
    exact ⟨arccos D, cos_arccos lo hi⟩

/-- For two quarter-wave layers the half trace is −(a/b + b/a)/2.
Distinct positive normalised admittances a and b force a gap. -/
theorem quarter_gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    -(a/b + b/a)/2 < -1 := by
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  field_simp
  linarith

/-- A nonzero real axial wavenumber in a uniform guide obeying the
separated dispersion relation requires frequency above cutoff. -/
theorem above_cutoff (ω v β κ : ℝ) (hf : 0 < ω) (hv : 0 < v)
    (hb : β ≠ 0) (h : ω^2 = v^2*(κ^2+β^2)) : v*κ < ω := by
  by_contra! hn
  have hs := mul_self_le_mul_self hf.le hn
  have hp : 0 < v^2 * β^2 := mul_pos (sq_pos_of_pos hv) (sq_pos_of_ne_zero hb)
  linarith

end PhyslibElectromagnetism.Modes
