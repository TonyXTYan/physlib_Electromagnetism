/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Passive two-mirror cavity

Normal incidence, power-normalised amplitudes, lossless mirrors with
nonnegative amplitude reflectivities a and b. The one-way *power*
survival p multiplies the returning field after two passes. For round-trip
phase φ relative to resonance, u = sin²(φ/2). Use exp(−iωt).

The paraxial ABCD section adapts QMKitChecks/Laser.lean at d059297c,
copyright (c) 2026 Tony Yan, MIT licence (LICENSE-QMKit). Ray height
is in metres and angle in radians. Positive radii face the cavity.
For instance L = 0.1 m, R₁ = 0.3 m and R₂ = 0.2 m give strict stability.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Etalon

/-- Squared modulus of the feedback denominator, g = a b p. -/
def airy (g u : ℝ) := (1-g)^2 + 4*g*u

/-- Complex reflected field from a real input mirror and a returning
amplitude d = b p. For phasor x+i y on the unit circle, its squared
modulus is the Airy reflected fraction, with u = (1−x)/2. -/
theorem reflected (a d x y : ℝ) (unit : x^2+y^2 = 1) :
    Complex.normSq (((a : ℂ) - d*(x+y*Complex.I)) / (1-a*d*(x+y*Complex.I))) =
      ((a-d)^2 + 4*(a*d)*((1-x)/2)) / airy (a*d) ((1-x)/2) := by
  rw [map_div₀]
  congr 1
  · simp [Complex.normSq_apply]
    linarith only [congrArg (fun u => d^2*u) unit]
  · simp [Complex.normSq_apply, airy]
    linarith only [congrArg (fun u => a^2*d^2*u) unit]

/-- The feedback sum is nonsingular for 0 ≤ g < 1 and u ≥ 0.
For example take two half-amplitude mirrors and p = 1. -/
theorem regular (g u : ℝ) (hg : 0 ≤ g) (h : g < 1) (hu : 0 ≤ u) :
    0 < airy g u := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr h)) (by positivity)

/-- Reflected, transmitted and dissipated fractions sum to one.
Absorption includes both the forward and reflected passes. -/
theorem balance (a b p u : ℝ) (h : 0 < airy (a*b*p) u) :
    ((a-b*p)^2+4*(a*b*p)*u)/airy (a*b*p) u +
    (1-a^2)*p*(1-b^2)/airy (a*b*p) u +
    (1-a^2)*(1-p)*(1+p*b^2)/airy (a*b*p) u = 1 := by
  rw [← add_div, ← add_div, div_eq_iff h.ne']
  unfold airy
  ring

/-- On resonance, reflection vanishes precisely at critical coupling. -/
theorem critical (a b p : ℝ) (h : a*b*p < 1) :
    (a-b*p)^2 / airy (a*b*p) 0 = 0 ↔ a = b*p := by
  have hd : airy (a*b*p) 0 ≠ 0 := by
    simp [airy, sub_ne_zero.mpr h.ne']
  simp [div_eq_zero_iff, hd, sub_eq_zero]

/-- With nonzero transmission numerator, this is the half-power
condition. A physical crossing requires u in [0,1]. -/
theorem half_power (g u : ℝ) :
    airy g u = 2*airy g 0 ↔ 4*g*u = (1-g)^2 := by
  unfold airy
  constructor <;> intro h <;> linarith

/-- Power decay over one round trip of duration T seconds, when the
field retains a factor g and τ is the energy lifetime in seconds. -/
theorem ring_down (T τ g : ℝ) (hg : 0 < g) (ht : τ ≠ 0)
    (h : T = -2*τ*Real.log g) : Real.exp (-T/τ) = g^2 := by
  rw [show -T/τ = Real.log g + Real.log g by rw [h]; field_simp; ring,
      Real.exp_add, Real.exp_log hg, sq]

/-- A length `l` that a ray goes, acting on its height and its angle. -/
def free (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, l; 0, 1]
/-- A mirror of the radius `R`. -/
noncomputable def bounce (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -2 / R, 1]

/-- Once to and fro from any place `x` between the mirrors: half the trace is `2 g₁ g₂ − 1`, and the determinant is 1. -/
theorem round_trip {L R₁ R₂ : ℝ} (x : ℝ) (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) :
    (free x * bounce R₁ * free L * bounce R₂ * free (L - x)).trace / 2 = 2 * ((1 - L / R₁) * (1 - L / R₂)) - 1 ∧ (free x * bounce R₁ * free L * bounce R₂ * free (L - x)).det = 1 := by
  constructor
  · simp [free, bounce, Matrix.trace_fin_two]
    field_simp; ring
  · simp only [Matrix.det_mul]
    simp [free, bounce, Matrix.det_fin_two_of]

/-- The two-mirror ray matrix has half trace 2g−1 with
g = (1−L/R₁)(1−L/R₂). Strict stability excludes the degenerate endpoints. -/
theorem stable (g : ℝ) : |2*g-1| < 1 ↔ 0 < g ∧ g < 1 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

open Complex
open scoped Real

/-- With `1/q = (D − A)/2B − i √(1 − m²)/|B|`, `m = (A + D)/2`, a beam comes back as it was. Its radius `w` is in the last part, which is `λ/πw²`: that is the formula of `cavityMode`. -/
theorem beam_returns {A B C D : ℝ} {k : ℂ} (hB : B ≠ 0) (hdet : A * D - B * C = 1) (hm : |(A + D) / 2| < 1)
    (hk : k = ((D - A) / (2 * B) : ℝ) - (√(1 - ((A + D) / 2) ^ 2) / |B| : ℝ) * I) :
    k ≠ 0 ∧ A + B * k ≠ 0 ∧ (C + D * k) / (A + B * k) = k := by
  set s := √(1 - ((A + D) / 2) ^ 2) with hs
  have m2 : ((A + D) / 2) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have s0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have s2 : s ^ 2 = 1 - ((A + D) / 2) ^ 2 := Real.sq_sqrt (by linarith)
  have b0 : 0 < |B| := abs_pos.2 hB
  have kim : k.im = -(s / |B|) := by
    rw [hk, sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_im, I_re]; ring
  have kne : k.im ≠ 0 := by rw [kim]; exact neg_ne_zero.2 (by positivity)
  have hk0 : k ≠ 0 := by rintro rfl; simp at kne
  have hd : (A : ℂ) + B * k ≠ 0 := by
    intro h
    have := congrArg im h
    simp at this
    exact this.elim hB kne
  refine ⟨hk0, hd, ?_⟩
  rw [div_eq_iff hd]
  -- `B k² + (A − D) k − C = 0`
  have q : (B : ℂ) ^ 2 * k ^ 2 + B * (A - D) * k - B * C = 0 := by
    have e : (B : ℂ) * k = ((D - A) / 2 : ℝ) - (B * (s / |B|) : ℝ) * I := by
      rw [hk]; push_cast
      have : (B : ℂ) ≠ 0 := by exact_mod_cast hB
      field_simp
    have t2 : (B * (s / |B|)) ^ 2 = 1 - ((A + D) / 2) ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, ← s2]; field_simp
    have t2c : ((B * (s / |B|) : ℝ) : ℂ) ^ 2 = 1 - ((A + D) / 2) ^ 2 := by exact_mod_cast t2
    have dc : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
    have : (B : ℂ) ^ 2 * k ^ 2 + B * (A - D) * k - B * C = (B * k) ^ 2 + (A - D) * (B * k) - B * C := by ring
    rw [this, e]
    push_cast at t2c ⊢
    linear_combination (-1 : ℂ) * t2c + dc + (B * (s / |B|) : ℂ) ^ 2 * I_sq
  have : (B : ℂ) * (C + D * k - k * (A + B * k)) = 0 := by linear_combination -q
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  linear_combination (mul_eq_zero.1 this).resolve_left hb

end PhyslibElectromagnetism.Etalon
