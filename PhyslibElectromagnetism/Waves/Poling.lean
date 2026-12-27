/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Second-harmonic exchange and pump depletion

Take forward collinear carriers exp(i(kz − ωt)). Let A = x + i y and
B = u + i v be envelopes normalised so their squared moduli are fractions
of incident intensity at ω and 2ω respectively. In a transparent uniform
transverse slice the nonlinear source terms are A′ = i conj(C A) B and
B′ = i C A². The coupling C = p + i q may include a signed domain
orientation and exp(−i Δk z), where Δk = k₂ − 2k₁. Coupling has units of
inverse length, with z measured in the corresponding length unit.

These local equations omit linear transport and absorption. The derivative
identity applies inside smooth domains. It does not require continuity of
the coupling across a domain wall.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Poling

open Real

/-- The lossless nonlinear source redistributes optical power between the
two waves. At any point with the stated four derivatives their sum of
squared moduli has zero derivative, for arbitrary coupling quadratures. -/
theorem manley_rowe (x y u v : ℝ → ℝ) (p q z : ℝ)
    (hx : HasDerivAt x (y z * (p*u z + q*v z) - x z * (p*v z - q*u z)) z)
    (hy : HasDerivAt y (x z * (p*u z + q*v z) + y z * (p*v z - q*u z)) z)
    (hu : HasDerivAt u (-(p*(2*x z*y z) + q*(x z^2 - y z^2))) z)
    (hv : HasDerivAt v (p*(x z^2 - y z^2) - q*(2*x z*y z)) z) :
    HasDerivAt (fun t => x t^2 + y t^2 + u t^2 + v t^2) 0 z := by
  exact ((((hx.pow 2).add (hy.pow 2)).add (hu.pow 2)).add (hv.pow 2)).congr_deriv (by ring)

/-- Real fundamental amplitude for real constant coupling g and no mismatch. -/
def fundamental (g z : ℝ) : ℝ := 1 / cosh (g*z)

/-- Imaginary harmonic amplitude for real constant coupling g and no mismatch. -/
def harmonic (g z : ℝ) : ℝ := sinh (g*z) / cosh (g*z)

/-- The phase-matched solution starts with unit fundamental and no harmonic. -/
theorem initial (g : ℝ) : fundamental g 0 = 1 ∧ harmonic g 0 = 0 := by
  simp [fundamental, harmonic]

/-- With no detuning or transport, the real fundamental and imaginary
harmonic solve the depleted coupled equations for any signed real g. -/
theorem matched (g z : ℝ) :
    HasDerivAt (fundamental g) (-g * fundamental g z * harmonic g z) z ∧
    HasDerivAt (harmonic g) (g * fundamental g z ^ 2) z := by
  have h := (hasDerivAt_id' z).const_mul g
  have hn := (cosh_pos (g*z)).ne'
  constructor
  · refine ((hasDerivAt_const z (1 : ℝ)).div h.cosh hn).congr_deriv ?_
    unfold fundamental harmonic
    field_simp
    ring
  · refine (h.sinh.div h.cosh hn).congr_deriv ?_
    unfold fundamental
    field_simp
    calc
      _ = g * (cosh (g*z)^2 - sinh (g*z)^2) := by ring
      _ = _ := by rw [cosh_sq_sub_sinh_sq, mul_one]

/-- For the matched solution, the converted power fraction tanh²(gz)
is exactly the missing fundamental power. -/
theorem depletion (g z : ℝ) :
    harmonic g z ^ 2 = tanh (g*z)^2 ∧
    fundamental g z ^ 2 + harmonic g z ^ 2 = 1 := by
  constructor
  · rw [tanh_eq_sinh_div_cosh, harmonic]
  · have hn := (cosh_pos (g*z)).ne'
    unfold fundamental harmonic
    field_simp
    exact (eq_sub_iff_add_eq.mp (cosh_sq_sub_sinh_sq (g*z)).symm)

end PhyslibElectromagnetism.Poling
