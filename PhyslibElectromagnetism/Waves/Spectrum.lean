/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic.Ring

/-!
# Finite spectra and wave propagation

Take N > 0 equally spaced samples of a complex scalar envelope on a periodic
time or space interval. Use the unnormalised negative-exponent DFT and the
inverse with a factor 1/N. H is a dimensionless, diagonal transfer function.

For a power-normalised temporal amplitude in √W, the sum of squares times
the step in seconds is the sampled energy in J. A phase-only step preserves
that energy. For spatial electric field samples this sum alone is not a
normal Poynting flux. In particular the contraction hypothesis need not
hold for evanescent transmission or for an unnormalised interface field.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Spectrum
open ZMod Finset
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- Propagate a periodic signal through the spectral multiplier H. -/
def propagate (H f : ZMod N → ℂ) : ZMod N → ℂ :=
  dft.symm (fun k => H k * dft f k)

/-- Adjoint identity for the unnormalised transform. Reversing the sample
index conjugates the kernel, independently of the envelope phase convention. -/
theorem adjoint (f g : ZMod N → ℂ) :
    ∑ k, dft f k * conj (g k) = ∑ j, f j * conj (dft g (-j)) := by
  simp only [dft_apply, smul_eq_mul, map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_neg, neg_neg, mul_comm k j, AddChar.map_neg_eq_conj]
  ring

/-- Parseval's identity with counting measure and the DFT scale N. -/
theorem parseval (f : ZMod N → ℂ) :
    ∑ k, ‖dft f k‖ ^ 2 = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sq_norm,
    ← Complex.mul_conj]
  rw [adjoint, dft_dft, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  ring

/-- A transfer of modulus at most one at every bin cannot increase the
sum of squared envelope magnitudes. -/
theorem contraction (H f : ZMod N → ℂ) (h : ∀ k, ‖H k‖ ≤ 1) :
    ∑ j, ‖propagate H f j‖ ^ 2 ≤ ∑ j, ‖f j‖ ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N from Nat.cast_pos.mpr (NeZero.pos N))
  rw [← parseval, ← parseval, propagate, LinearEquiv.apply_symm_apply]
  refine sum_le_sum fun k _ => ?_
  rw [Complex.norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (h k))

/-- Arbitrary phase-only transfer preserves the sampled envelope norm. -/
theorem phase_only (H f : ZMod N → ℂ) (h : ∀ k, ‖H k‖ = 1) :
    ∑ j, ‖propagate H f j‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  apply mul_left_cancel₀ (show (N : ℝ) ≠ 0 from NeZero.ne _)
  rw [← parseval, ← parseval, propagate, LinearEquiv.apply_symm_apply]
  simp only [Complex.norm_mul, h, one_mul]

end PhyslibElectromagnetism.Spectrum
