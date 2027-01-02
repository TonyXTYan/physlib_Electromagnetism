/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-path interference

Take nonnegative field magnitudes a,b in √W immediately before an ideal
balanced combiner. Its static phases are included in φ, in radians.
The degree of coherence has magnitude v between zero and one.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Interference

/-- Bright-port power in watts. Negating the cosine gives the other port. -/
def port (a b v φ : ℝ) := (a^2+b^2)/2 + v*a*b*Real.cos φ

/-- A port cannot go below the mismatch floor plus the incoherent
contribution. Equality holds at destructive interference. -/
theorem floor_bound (a b v φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    (a-b)^2/2 + (1-v)*a*b ≤ port a b v φ := by
  unfold port
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ)
    (show 0 ≤ v*a*b by positivity)]

/-- Complementary ports conserve power and give the balanced beat signal. -/
theorem balanced (a b v φ : ℝ) :
    port a b v φ + port a b v (φ+Real.pi) = a^2+b^2 ∧
    port a b v φ - port a b v (φ+Real.pi) = 2*v*a*b*Real.cos φ := by
  unfold port
  rw [Real.cos_add_pi]
  constructor <;> ring

/-- Fringe contrast for nonzero total light, for instance a = b = 1. -/
theorem visibility (a b v : ℝ) (h : 0 < a^2+b^2) (hv : 0 ≤ v) :
    (port a b v 0 - port a b v Real.pi)/(port a b v 0 + port a b v Real.pi) =
      2*v*a*b/(a^2+b^2) ∧ 2*v*a*b/(a^2+b^2) ≤ v := by
  obtain ⟨hp,hm⟩ := balanced a b v 0
  rw [zero_add] at hp hm
  rw [hp,hm,Real.cos_zero, mul_one]
  exact ⟨rfl, (div_le_iff₀ h).mpr (by linarith only [mul_nonneg hv (sq_nonneg (a-b))])⟩

/-- Moving one Michelson mirror in vacuum by λ/4 interchanges outputs.
Lengths are in metres, positive travel lengthens the first arm. -/
theorem michelson (a b v x lam : ℝ) (hl : 0 < lam) :
    port a b v (4*Real.pi*(x+lam/4)/lam) =
    port a b v (4*Real.pi*x/lam + Real.pi) := by
  congr 1
  field_simp

/-- The endpoint difference of the sine primitive for a rectangular
heterodyne exposure of half-width h, with beat angular frequency ω. -/
theorem beat (φ ω h : ℝ) :
    Real.sin (φ+ω*h) - Real.sin (φ-ω*h) = 2*Real.cos φ*Real.sin (ω*h) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Rectangular average in beat phase, for nonzero half-span x.
For a receiver gate of duration T seconds take x = π Δν T. -/
theorem rectangular (φ x : ℝ) (hx : x ≠ 0) :
    (∫ t in φ-x..φ+x, Real.cos t)/(2*x) = Real.cos φ*(Real.sin x/x) := by
  rw [integral_cos, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- Circular vacuum Sagnac loop in laboratory time. For circumference
2πR and signed rim speed RΩ with |RΩ| < c, multiply the travel-time
difference by c and remove the quadratic speed correction. This gives
the first-order path used for projected area πR². The rest case Ω = 0
is admissible. No moving medium or detector clock conversion is assumed. -/
theorem sagnac (R Ω c : ℝ) (hc : 0 < c) (hv : |R*Ω| < c) :
    c*(2*Real.pi*R/(c-R*Ω) - 2*Real.pi*R/(c+R*Ω))*(1-(R*Ω/c)^2) =
      4*(Real.pi*R^2)*Ω/c := by
  rw [abs_lt] at hv
  have hm : 0 < c-R*Ω := by linarith
  have hp : 0 < c+R*Ω := by linarith
  field_simp
  ring

end PhyslibElectromagnetism.Interference
