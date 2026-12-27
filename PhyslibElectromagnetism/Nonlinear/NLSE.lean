/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A fundamental bright soliton

Use the forward optical carrier exp(i(kz − ωt)), retarded time in units
of a positive width T and distance in dispersion lengths T²/|β₂|. Scale
the squared envelope magnitude by |β₂|/(γ T²). Here β₂ < 0 and γ > 0.
With only quadratic dispersion and instantaneous Kerr response the
lossless equation becomes ∂z A = i ∂tt A / 2 + i |A|² A.

The result holds on the whole real time axis. Periodic time windows
and higher-order perturbations require separate treatment.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.NLSE

open Real

/-- Unit peak amplitude, with squared amplitude equal to normalised power. -/
def pulse (t : ℝ) : ℝ := 1 / cosh t

private theorem pulse_deriv (t : ℝ) :
    HasDerivAt pulse (-sinh t / cosh t ^ 2) t := by
  exact ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_cosh t)
    (cosh_pos t).ne').congr_deriv (by ring)

/-- The sech profile balances the cubic term against its curvature. -/
theorem curvature (t : ℝ) :
    HasDerivAt (deriv pulse) (pulse t - 2 * pulse t ^ 3) t := by
  rw [show deriv pulse = fun u => -sinh u / cosh u ^ 2 from
    funext fun u => (pulse_deriv u).deriv]
  have hn := (cosh_pos t).ne'
  refine ((hasDerivAt_sinh t).neg.div ((hasDerivAt_cosh t).pow 2)
    (pow_ne_zero 2 hn)).congr_deriv ?_
  unfold pulse
  field_simp
  simp only [Pi.pow_apply, Pi.neg_apply]
  linear_combination -2 * cosh t ^ 4 * cosh_sq_sub_sinh_sq t

/-- Real quadrature of the soliton. -/
def x (z t : ℝ) : ℝ := cos (z / 2) * pulse t

/-- Imaginary quadrature of the soliton. -/
def y (z t : ℝ) : ℝ := sin (z / 2) * pulse t

private theorem scaled_curvature (c t : ℝ) :
    deriv (deriv fun u => c * pulse u) t = c * (pulse t - 2 * pulse t ^ 3) := by
  rw [show deriv (fun u => c * pulse u) = fun u => c * deriv pulse u by
    funext u
    rw [((pulse_deriv u).const_mul c).deriv, (pulse_deriv u).deriv]]
  exact ((curvature t).const_mul c).deriv

/-- The power profile is translation-invariant in the propagation coordinate. -/
theorem power (z t : ℝ) : x z t ^ 2 + y z t ^ 2 = pulse t ^ 2 := by
  unfold x y
  rw [mul_pow, mul_pow, ← add_mul, cos_sq_add_sin_sq, one_mul]

/-- Both quadratures of sech(t) exp(iz/2) satisfy the focusing nonlinear
Schrödinger equation. The two inner derivatives are in retarded time. -/
theorem fundamental_soliton (z t : ℝ) :
    HasDerivAt (fun u => x u t) (-(deriv (deriv (y z)) t) / 2 -
      (x z t ^ 2 + y z t ^ 2) * y z t) z ∧
    HasDerivAt (fun u => y u t) (deriv (deriv (x z)) t / 2 +
      (x z t ^ 2 + y z t ^ 2) * x z t) z := by
  rw [power]
  have h := (hasDerivAt_id' z).div_const 2
  unfold x y
  rw [scaled_curvature, scaled_curvature]
  constructor
  · exact (h.cos.mul_const (pulse t)).congr_deriv (by ring)
  · exact (h.sin.mul_const (pulse t)).congr_deriv (by ring)

end PhyslibElectromagnetism.NLSE
