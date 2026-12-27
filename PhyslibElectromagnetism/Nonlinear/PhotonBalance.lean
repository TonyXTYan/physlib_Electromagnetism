/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Waves.Spectrum
public import PhyslibElectromagnetism.Nonlinear.ThreeWave
public import Mathlib.Tactic.FieldSimp

/-!
# Spectral photon balance with a delayed response

For a positive carrier ω₀ take exp(i(kz − ω₀t)) in a moving frame.
At a fixed z in metres let f be N > 0 periodic samples of the power
envelope in √W. Use the unnormalised negative-exponent DFT. The physical
detuning Ω is the negative of the signed DFT frequency in rad/s.

A real phase rate R in rad/m can depend on the intensity history through a
real causal response. The nonlinear term in spectral bin k is i times the
DFT of R f times wₖ. For a shock time τ, wₖ = 1 + τ Ωₖ. At τ = 1/ω₀ with
all absolute frequencies positive, dividing spectral power by wₖ gives
photon flux up to one common scale. With wₖ = 1 the sum measures power.
The result is local in z for the finite spectral equations. It allows
real diagonal dispersion and excludes gain, loss and external injection.
-/

@[expose] public section

namespace PhyslibElectromagnetism.PhotonBalance
open ZMod Finset
open Complex (I)
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- Multiplication by a real response has zero imaginary expectation,
even when it depends on the whole intensity history. -/
theorem real_response (f : ZMod N → ℂ) (R : ZMod N → ℝ) :
    ∑ k, (dft (fun j => (R j : ℂ) * f j) k * conj (dft f k)).im = 0 := by
  rw [← Complex.im_sum, Spectrum.adjoint, dft_dft, Complex.im_sum]
  refine sum_eq_zero fun j _ => ?_
  simp only [neg_neg, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.conj_im, Complex.conj_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.natCast_im, Complex.natCast_re]
  ring

/-- For differentiable spectral amplitudes satisfying the lossless evolution
law at z, the inverse-frequency-weighted power sum has zero derivative.
Nonzero signed weights suffice algebraically. For photon flux use positive
weights equal to absolute angular frequency divided by carrier frequency. -/
theorem action_rate (A : ZMod N → ℝ → ℂ) (z : ℝ) (f : ZMod N → ℂ)
    (R w phase : ZMod N → ℝ) (hw : ∀ k, w k ≠ 0)
    (ha : ∀ k, A k z = dft f k)
    (he : ∀ k, HasDerivAt (A k)
      (I * ((phase k : ℂ) * A k z +
        (w k : ℂ) * dft (fun j => (R j : ℂ) * f j) k)) z) :
    HasDerivAt (fun s => ∑ k, ‖A k s‖ ^ 2 / w k) 0 z := by
  let g := dft (fun j => (R j : ℂ) * f j)
  have h (k : ZMod N) : HasDerivAt (fun s => ‖A k s‖ ^ 2 / w k)
      (-2 * (g k * conj (dft f k)).im) z := by
    refine ((ThreeWave.power_rate (A k) z (w k) (phase k) (g k) (he k)).div_const
      (w k)).congr_deriv ?_
    rw [ha]
    field_simp [hw k]
  refine (HasDerivAt.fun_sum (u := univ) (fun k _ => h k)).congr_deriv ?_
  rw [← mul_sum, show ∑ k, (g k * conj (dft f k)).im = 0 from real_response f R, mul_zero]

end PhyslibElectromagnetism.PhotonBalance
