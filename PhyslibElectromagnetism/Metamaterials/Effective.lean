/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Spherical mixtures, passive rings and slab retrieval

Use relative parameters in the medium rest frame and exp(+iωt) phasors.
The quasistatic spherical dipole closures below use complex host h,
inclusion i and effective response x. The volume fraction f is physically
between zero and one. Only the denominator conditions enter the algebra.
The ring is a separate single-resonance approximation. None of these
assumptions identifies a local bulk medium from an arbitrary microstructure.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Effective

open Complex (I)

/-- The Maxwell–Garnett dipole balance has at most one admissible solution.
The candidate must also satisfy `x + 2*h ≠ 0`, which can fail when the
host parameter vanishes. -/
theorem maxwell_garnett (h i x : ℂ) (f : ℝ)
    (hi : i + 2*h ≠ 0) (hx : x + 2*h ≠ 0)
    (hd : i + 2*h - f*(i-h) ≠ 0) :
    (x-h)/(x+2*h) = f * ((i-h)/(i+2*h)) ↔
      x = h*(i+2*h+2*f*(i-h))/(i+2*h-f*(i-h)) := by
  rw [eq_div_iff hd, ← mul_div_assoc, div_eq_div_iff hx hi]
  constructor <;> intro h₁ <;> linear_combination h₁

/-- For spheres embedded in the unknown effective medium, vanishing
mean polarisation is equivalent to the Bruggeman quadratic. Select
the physical root by additional passivity and continuity conditions. -/
theorem bruggeman (h i x : ℂ) (f : ℝ) (hi : i+2*x ≠ 0) (hh : h+2*x ≠ 0) :
    (1-(f:ℂ))*((h-x)/(h+2*x)) + f*((i-x)/(i+2*x)) = 0 ↔
      2*x^2 - ((2-3*f)*h+(3*f-1)*i)*x - h*i = 0 := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hh hi, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hh hi)]
  constructor <;> intro h₁ <;> linear_combination -h₁

/-- For filling F ≥ 0 and nonnegative damping γ in Hz, a split-ring
Lorentz term has nonpositive imaginary part at positive frequency f in Hz.
Exclude the ideal lossless pole. The real detuning a is f₀² − f². -/
theorem ring_passive (F γ f a : ℝ) (hF : 0 ≤ F) (hγ : 0 ≤ γ) (hf : 0 < f)
    (hp : a^2+(γ*f)^2 ≠ 0) :
    (1 + ((F*f^2 : ℝ) : ℂ) / ((a:ℂ)+I*((γ*f : ℝ) : ℂ))).im ≤ 0 := by
  have hd : 0 < a^2+(γ*f)^2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  simp [-Complex.ofReal_pow, Complex.div_im, Complex.normSq_apply, ← pow_two]
  exact div_nonneg (by positivity) hd.le

/-- A slab of thickness d metres at free-space wavenumber k in rad/m has
identical complex propagation factors for every integer index shift
2πm/(kd). A single normal-incidence measurement cannot resolve this choice. -/
theorem branch (n : ℂ) (k d : ℝ) (hk : 0 < k) (hd : 0 < d) (m : ℤ) :
    Complex.exp (-I * (n + (m:ℂ)*(2*Real.pi)/(k*d)) * k * d) =
    Complex.exp (-I*n*k*d) := by
  have h : -I * (n + (m:ℂ)*(2*Real.pi)/(k*d)) * k * d =
      -I*n*k*d + ((-m:ℤ):ℂ)*(2*Real.pi*I) := by
    push_cast
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end PhyslibElectromagnetism.Effective
