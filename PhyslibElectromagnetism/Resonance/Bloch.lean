/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-!
# Free Bloch evolution and a spin echo

Use right-handed rotating axes, normalised equilibrium magnetisation (0,0,1)
and the proton convention d**M**/dt = γ **M** × **B** before relaxation.
Positive angular detuning ω turns +x towards −y. With time in seconds, ω
is in rad/s and the constant rates r₁ = 1/T₁ and r₂ = 1/T₂ are in s⁻¹.
Zero rates are lossless limits. No drive acts during a free interval.

The derivative identities hold for all real rates. Interpreting the
exponentials as attenuation needs nonnegative rates and forward time.
Each packet has one static offset. The echo assumes an ideal instantaneous
x half-turn, with no diffusion, exchange or pulse imperfections.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Bloch

open Real

/-- Transverse x component after a free interval starting at (a,b). -/
def mx (a b ω r t : ℝ) : ℝ :=
  exp (-r*t) * (a*cos (ω*t) + b*sin (ω*t))

/-- Transverse y component after a free interval starting at (a,b). -/
def my (a b ω r t : ℝ) : ℝ :=
  exp (-r*t) * (b*cos (ω*t) - a*sin (ω*t))

/-- Longitudinal recovery from z towards unit equilibrium. -/
def mz (z r t : ℝ) : ℝ := 1 + (z-1) * exp (-r*t)

/-- The free solution starts at the prescribed magnetisation. -/
theorem initial (a b z ω r₁ r₂ : ℝ) :
    mx a b ω r₂ 0 = a ∧ my a b ω r₂ 0 = b ∧ mz z r₁ 0 = z := by
  simp [mx, my, mz]

/-- These smooth functions solve the three rotating-frame Bloch equations
for constant detuning and relaxation rates, without a transverse drive. -/
theorem equations (a b z ω r₁ r₂ t : ℝ) :
    HasDerivAt (mx a b ω r₂) (ω * my a b ω r₂ t - r₂ * mx a b ω r₂ t) t ∧
    HasDerivAt (my a b ω r₂) (-ω * mx a b ω r₂ t - r₂ * my a b ω r₂ t) t ∧
    HasDerivAt (mz z r₁) (r₁ * (1 - mz z r₁ t)) t := by
  have h := (hasDerivAt_id' t).const_mul ω
  have d := ((hasDerivAt_id' t).const_mul (-r₂)).exp
  refine ⟨(d.mul ((h.cos.const_mul a).add (h.sin.const_mul b))).congr_deriv ?_,
    (d.mul ((h.cos.const_mul b).sub (h.sin.const_mul a))).congr_deriv ?_,
    (((((hasDerivAt_id' t).const_mul (-r₁)).exp).const_mul (z-1)).const_add 1).congr_deriv ?_⟩
  · simp only [mx, my, Pi.add_apply]
    ring
  · simp only [mx, my, Pi.sub_apply]
    ring
  · unfold mz
    ring

/-- Squared transverse length is independent of detuning. With zero r
the precession preserves length exactly. -/
theorem transverse_sq (a b ω r t : ℝ) :
    (mx a b ω r t)^2 + (my a b ω r t)^2 = (a^2+b^2) * exp (-r*t)^2 := by
  unfold mx my
  calc
    _ = (a^2+b^2) * exp (-r*t)^2 * (sin (ω*t)^2 + cos (ω*t)^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

/-- Nonnegative relaxation and elapsed time cannot increase the transverse
length or the longitudinal distance from equilibrium. -/
theorem contraction (a b z ω r₁ r₂ t : ℝ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (ht : 0 ≤ t) :
    (mx a b ω r₂ t)^2 + (my a b ω r₂ t)^2 ≤ a^2 + b^2 ∧
    |mz z r₁ t - 1| ≤ |z - 1| := by
  have bound (r : ℝ) (hr : 0 ≤ r) : exp (-r*t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  constructor
  · rw [transverse_sq]
    exact mul_le_of_le_one_right (add_nonneg (sq_nonneg a) (sq_nonneg b))
      (pow_le_one₀ (exp_pos _).le (bound r₂ h₂))
  · rw [mz, add_sub_cancel_left, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (bound r₁ h₁)

/-- At the end of two equal intervals about an ideal x half-turn, the
transverse packet refocuses along +x for a positive initial x component.
Both intervals contribute to T₂ decay, even for nonzero static detuning. -/
theorem echo (a ω r τ : ℝ) :
    let x := mx a 0 ω r τ
    let y := my a 0 ω r τ
    mx x (-y) ω r τ = a * exp (-r * (2*τ)) ∧ my x (-y) ω r τ = 0 := by
  dsimp only [mx, my]
  constructor
  · rw [show -r * (2*τ) = -r*τ + -r*τ by ring, exp_add]
    calc
      _ = a * (exp (-r*τ) * exp (-r*τ)) * (sin (ω*τ)^2 + cos (ω*τ)^2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  · ring

end PhyslibElectromagnetism.Bloch
