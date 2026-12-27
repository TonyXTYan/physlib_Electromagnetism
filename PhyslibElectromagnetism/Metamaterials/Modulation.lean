/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Frequency conversion in matched resonator chains

Take exp(+iωt) in the rest frame. For a finite set of positive frequency
channels the squared amplitudes count photon flux in units of incident
flux. The dimensionless Hermitian matrix H represents detuning plus a
prescribed real periodic resonance shift divided by the positive amplitude
linewidth. The external fraction η is between zero and one in passive
devices. Changing a photon frequency can exchange energy with the bias.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Modulation

open Complex (I normSq)
open scoped ComplexConjugate
open Finset

/-- The expectation of the Hermitian modulation matrix is real. -/
theorem hermitian_drive {n : ℕ} (H : Fin n → Fin n → ℂ) (z : Fin n → ℂ)
    (hh : ∀ j k, conj (H j k) = H k j) :
    (∑ j, conj (z j) * (∑ k, H j k * z k)).im = 0 := by
  have h : conj (∑ j, conj (z j) * (∑ k, H j k * z k)) =
      ∑ j, conj (z j) * (∑ k, H j k * z k) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply, hh, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  have h' := congrArg Complex.im h
  rw [Complex.conj_im] at h'
  linarith

/-- For incident x, scaled cavity field z and emitted y, all outgoing
photon flux plus the intrinsic loss equals the incident flux. H can
couple arbitrarily many channels. This includes the finite Floquet
matrix of a single sinusoidally tuned resonator. -/
theorem photon_balance {n : ℕ} (H : Fin n → Fin n → ℂ) (η : ℝ)
    (x y z : Fin n → ℂ) (hh : ∀ j k, conj (H j k) = H k j)
    (hx : ∀ j, x j = z j + I * (∑ k, H j k * z k))
    (hy : ∀ j, y j = x j - 2*η*z j) :
    ∑ j, (normSq (y j) + 4*η*(1-η)*normSq (z j)) = ∑ j, normSq (x j) := by
  have h := hermitian_drive H z hh
  rw [Complex.im_sum] at h
  calc
    _ = ∑ j, (normSq (x j) + 4*η*(conj (z j) * (∑ k, H j k * z k)).im) := by
      refine sum_congr rfl fun j _ => ?_
      rw [hy, hx]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]

/-- Direct amplitude a and a frequency-converted return path b acquire
opposite bias phases on reversing the direction. A directional power
difference requires a nonzero sine s and a quadrature between the paths.
For a physical phase, c and s are its cosine and sine. -/
theorem two_path_bias (a b : ℂ) (c s : ℝ) :
    normSq (a + b * (c + I*s)) - normSq (a + b * (c - I*s)) =
      4*s*(a*conj b).im := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- In the stationary Kerr equation x(1+(d−sx)²)=1, x is stored energy
relative to the on-resonance value. For three linewidths of detuning
and equal peak shift, the two off-resonance roots satisfy a quadratic. -/
theorem kerr_three_branches (x : ℝ) :
    x*(1+(3-3*x)^2) = 1 ↔ x = 1 ∨ 9*x^2-9*x+1 = 0 := by
  have h : x*(1+(3-3*x)^2) - 1 = (x-1)*(9*x^2-9*x+1) := by ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]

end PhyslibElectromagnetism.Modulation
