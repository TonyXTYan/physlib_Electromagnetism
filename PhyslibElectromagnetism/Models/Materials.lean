/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Passive electric oscillators

A stationary isotropic medium has one polarisation coordinate P in C/m²
and polarisation current J = P′ in A/m² per oscillator. Write ω₀ in rad/s,
γ in s⁻¹ and κ = ε₀ times the positive oscillator strength in s⁻².
The constitutive law is J′ + γJ + ω₀² P = κ E in SI units.

For exp(+iωt) the Laplace variable is s = iω. The retarded underdamped
kernel below is the response per unit κ to a delta impulse, with zero
polarisation and unit current just afterwards. No assumption of finite
steady state at an undamped resonance is made.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Materials

open Real

/-- A root s = x + i y of s² + γs + ω₀² lies in the closed left half-plane
when γ ≥ 0. Equivalently, the complex frequency has nonnegative imaginary
part. Includes a Drude root at zero. -/
theorem pole_location (x y γ ω₀ : ℝ) (hγ : 0 ≤ γ)
    (hr : x^2 - y^2 + γ*x + ω₀^2 = 0) (hi : (2*x + γ)*y = 0) :
    x ≤ 0 := by
  rcases mul_eq_zero.mp hi with h | h
  · linarith
  · subst y
    by_contra! hx
    nlinarith [sq_nonneg ω₀, mul_nonneg hγ hx.le, sq_pos_of_pos hx]

/-- The oscillator storage rate equals supplied power density minus
damping loss at any time satisfying the constitutive law with κ > 0. -/
theorem storage_rate (P J : ℝ → ℝ) (t E γ ω₀ κ : ℝ) (hκ : 0 < κ)
    (hp : HasDerivAt P (J t) t)
    (hj : HasDerivAt J (κ*E - γ*J t - ω₀^2 * P t) t) :
    HasDerivAt (fun s => ((J s)^2 + ω₀^2 * (P s)^2) / (2*κ))
      (E * J t - γ * (J t)^2 / κ) t := by
  refine (((hj.pow 2).add ((hp.pow 2).const_mul (ω₀^2))).div_const (2*κ)).congr_deriv ?_
  field_simp
  ring

/-- For nonnegative damping and positive coupling the storage rate
cannot exceed the electrical input power density. -/
theorem passive (E J γ κ : ℝ) (hγ : 0 ≤ γ) (hκ : 0 < κ) :
    E*J - γ*J^2 / κ ≤ E*J :=
  sub_le_self _ (div_nonneg (mul_nonneg hγ (sq_nonneg J)) hκ.le)

/-- Positive-time branch of the impulse kernel. Here a = γ/2 and
b = √(ω₀² − a²) > 0. The causal continuation is zero for t < 0. -/
def response (a b t : ℝ) := exp (-a*t) * sin (b*t) / b

/-- Right-hand branch of the polarisation current after an impulse. -/
def current (a b t : ℝ) := exp (-a*t) * (cos (b*t) - a * sin (b*t) / b)

/-- The smooth branch starts with zero displacement and unit velocity. -/
theorem impulse_initial (a b : ℝ) : response a b 0 = 0 ∧ current a b 0 = 1 := by
  simp [response, current]

/-- After an impulse the smooth branch solves the unforced equation
with damping 2a and squared resonance a²+b². For a passive underdamped
oscillator choose a ≥ 0 and b > 0. -/
theorem impulse_equation (a b t : ℝ) (hb : 0 < b) :
    HasDerivAt (response a b) (current a b t) t ∧
    HasDerivAt (current a b) (-(2*a)*current a b t - (a^2+b^2)*response a b t) t := by
  have h := (hasDerivAt_id' t).const_mul b
  have d := ((hasDerivAt_id' t).const_mul (-a)).exp
  constructor
  · refine ((d.mul h.sin).div_const b).congr_deriv ?_
    unfold current
    field_simp
    ring
  · refine (d.mul (h.cos.sub ((h.sin.const_mul a).div_const b))).congr_deriv ?_
    simp only [current, response, Pi.sub_apply]
    field_simp
    ring

end PhyslibElectromagnetism.Materials
