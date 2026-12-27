/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Homogeneous solutions and sidebands in a driven Kerr ring

Use the dimensionless Lugiato–Lefever equation in a rotating frame with
real pump F, detuning δ and unit amplitude decay and Kerr coefficient.
The dispersive term is i D ∂θθ A / 2 on the circle, with D positive for
anomalous dispersion. A homogeneous steady field x + i y satisfies
F = x − (δ − I)y and y = −(δ − I)x with intensity I = x² + y².

In quadratures aligned with that field, the amplitude and phase
perturbations of azimuthal mode m obey the linear system below with
d = δ + D m²/2. These results concern the homogeneous solution and
the onset of linear growth. They do not classify nonlinear attractors.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Resonator

/-- Squared drive required at a given homogeneous intensity. -/
def pumpPower (δ I : ℝ) : ℝ := I * (1 + (δ - I) ^ 2)

/-- The cubic response is necessary and sufficient for a homogeneous
steady state at intensity I, including the zero-drive solution. -/
theorem steady_iff (δ F I : ℝ) :
    (∃ x y : ℝ, I = x^2 + y^2 ∧ F = x - (δ - I)*y ∧ y = -(δ - I)*x) ↔
      pumpPower δ I = F^2 := by
  unfold pumpPower
  constructor
  · rintro ⟨x, y, hi, hf, hy⟩
    rw [hf, hy]
    rw [hy] at hi
    linear_combination (1 + (δ - I)^2) * hi
  · intro h
    have hn : 1 + (δ - I)^2 ≠ 0 := by positivity
    let x := F / (1 + (δ - I)^2)
    refine ⟨x, -(δ - I) * x, ?_, ?_, rfl⟩
    · unfold x
      rw [mul_pow, ← one_add_mul, div_pow, ← h]
      field_simp
    · unfold x
      field_simp
      ring

/-- Squared growth rate before unit damping in the mode with effective
detuning d. A negative value gives oscillatory decay. -/
def gainSq (d I : ℝ) : ℝ := I^2 - (2*I - d)^2

/-- A nonzero pair of mode quadratures growing at a positive real rate. -/
def growingMode (d I : ℝ) : Prop :=
  ∃ g x y : ℝ, 0 < g ∧ (x ≠ 0 ∨ y ≠ 0) ∧
    g*x = -x + (d - I)*y ∧ g*y = -y + (3*I - d)*x

/-- The linearised sideband equations admit a growing real eigenmode
exactly when the squared undamped gain exceeds one. -/
theorem growing_iff (d I : ℝ) : growingMode d I ↔ 1 < gainSq d I := by
  unfold growingMode gainSq
  constructor
  · rintro ⟨g, x, y, hg, hne, hx, hy⟩
    have he : (g+1)^2 = I^2 - (2*I-d)^2 := by
      rcases hne with h | h
      · apply mul_right_cancel₀ h
        linear_combination (g+1)*hx + (d-I)*hy
      · apply mul_right_cancel₀ h
        linear_combination (g+1)*hy + (3*I-d)*hx
    rw [← he]
    nlinarith
  · intro h
    let r := Real.sqrt (I^2 - (2*I-d)^2)
    have hr : r^2 = I^2 - (2*I-d)^2 := Real.sq_sqrt (by linarith)
    have hp : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
    refine ⟨r-1, d-I, r, by linarith, Or.inr (by linarith), by ring, ?_⟩
    linear_combination hr

/-- A homogeneous perturbation grows exactly on the descending branch
of the pump-power curve. Equality corresponds to a marginal mode. -/
theorem homogeneous_growth_iff (δ I : ℝ) :
    growingMode δ I ↔ deriv (pumpPower δ) I < 0 := by
  have h := hasDerivAt_id' I
  have h' := h.mul (((h.const_sub δ).pow 2).const_add 1)
  rw [growing_iff, show deriv (pumpPower δ) I = 1 - gainSq δ I by
    exact h'.deriv.trans (by simp only [Pi.pow_apply, gainSq]; ring)]
  exact sub_neg.symm

end PhyslibElectromagnetism.Resonator
