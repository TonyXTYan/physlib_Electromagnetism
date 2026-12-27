/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Travelling-wave ports and coherent passivity

Use peak phasors exp(+iωt) in a lossless port. Resolve the tangential
electric field e and the matching component h of −Z₀ ẑ × H, both in V/m.
For a propagating channel Y > 0 is the positive real modal admittance
in units of the vacuum admittance. For the two-port criterion take
power-normalised waves and a symmetric reciprocal scattering matrix
with the same reference impedance on both sides.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Ports

open scoped ComplexConjugate

/-- Up to the common factor 1/(2Z₀), normal Poynting flux equals the
forward power minus backward power. No interference term remains. -/
theorem travelling_flux (a b : ℂ) (Y : ℝ) :
    let e := a+b
    let h := (Y : ℂ)*(a-b)
    (conj e*h).re = Y * (Complex.normSq a - Complex.normSq b) := by
  dsimp only
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

private theorem parallelogram (a b : ℂ) :
    Complex.normSq (a+b) + Complex.normSq (a-b) =
      2 * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- A symmetric reciprocal two-port is passive for every coherent
illumination exactly when neither the even nor the odd input is amplified.
A single one-sided power check does not imply both bounds. -/
theorem passive_iff (r t : ℂ) :
    (∀ a b : ℂ, Complex.normSq (r*a+t*b) + Complex.normSq (t*a+r*b) ≤
      Complex.normSq a + Complex.normSq b) ↔
      Complex.normSq (r+t) ≤ 1 ∧ Complex.normSq (r-t) ≤ 1 := by
  constructor
  · intro h
    constructor
    · have hp := h 1 1
      simp only [mul_one, add_comm t r, map_one] at hp
      linarith
    · have hm := h 1 (-1)
      simp only [mul_one, mul_neg, ← sub_eq_add_neg, show t-r = -(r-t) by ring,
        Complex.normSq_neg, map_one] at hm
      linarith
  · rintro ⟨hp,hm⟩ a b
    have hs := parallelogram (r*a+t*b) (t*a+r*b)
    rw [show r*a+t*b+(t*a+r*b)=(r+t)*(a+b) by ring,
      show r*a+t*b-(t*a+r*b)=(r-t)*(a-b) by ring, map_mul, map_mul] at hs
    linarith only [hs, parallelogram a b,
      mul_le_mul_of_nonneg_right hp (Complex.normSq_nonneg (a+b)),
      mul_le_mul_of_nonneg_right hm (Complex.normSq_nonneg (a-b))]

/-- In a lossless reference section the reflection picks up the
round-trip phase and transmission the two one-way phases. Their
individual powers are invariant under moving the two port planes. -/
theorem reference_planes (r t p q : ℂ)
    (hp : Complex.normSq p = 1) (hq : Complex.normSq q = 1) :
    Complex.normSq (p*p*r) = Complex.normSq r ∧
      Complex.normSq (p*q*t) = Complex.normSq t := by
  simp only [map_mul, hp, hq, one_mul, and_self]

end PhyslibElectromagnetism.Ports
