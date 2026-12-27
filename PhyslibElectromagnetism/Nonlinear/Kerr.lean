/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Nonlinear.ThreeWave
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Self-phase, cross-phase and four-wave exchange

Assume lossless scalar optical modes with carriers exp(i(kz − ωt)), complex
amplitudes in √W and forward distance z in m. Kerr phase coefficients are
real. In a mixing term, g includes the phase mismatch and has units
1/(W m). The carrier weights are positive frequency ratios to a common
reference. The algebra uses only their sum rule. No linear dispersion,
Raman response or coupling to other frequencies is included.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Kerr

open scoped ComplexConjugate
open Complex (I)
open PhyslibElectromagnetism.ThreeWave (power_rate)

/-- Constant phase rate r in rad/m. -/
noncomputable def rotate (A : ℂ) (r z : ℝ) := A * Complex.exp ((↑(r*z) : ℂ) * I)

/-- The exact phase flow preserves amplitude for every real rate. -/
theorem amplitude (A : ℂ) (r z : ℝ) : ‖rotate A r z‖ = ‖A‖ := by
  rw [rotate, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Without coherent exchange, a copolarised neighbour of constant power P
contributes twice its power to the phase. Set P = 0 for self-phase alone.
The formula solves the nonlinear phase equation with initial field A. -/
theorem spm_xpm (A : ℂ) (γ P z : ℝ) :
    let r := γ * (‖A‖^2 + 2*P)
    rotate A r 0 = A ∧
    HasDerivAt (rotate A r)
      (I * (γ * (‖rotate A r z‖^2 + 2*P) : ℝ) * rotate A r z) z := by
  dsimp only
  constructor
  · simp [rotate]
  · rw [amplitude]
    generalize γ * (‖A‖^2 + 2*P) = r
    have h := ((hasDerivAt_id' z).const_mul r).ofReal_comp
    refine (((h.mul_const I).cexp).const_mul A).congr_deriv ?_
    unfold rotate
    ring_nf

/-- At a smooth point where the coupled equations hold, one signed
exchange rate determines all four photon flux derivatives. Real phase
rates a,b,c,d may include arbitrary self- and cross-phase shifts. The
carrier sum rule gives zero derivative of total power. -/
theorem manley_rowe (A B C D : ℝ → ℂ) (z a b c d w x y v : ℝ) (g : ℂ)
    (hs : w+x = y+v)
    (ha : HasDerivAt A (I * (a * A z + w * (conj (g*B z) * (C z*D z)))) z)
    (hb : HasDerivAt B (I * (b * B z + x * (conj (g*A z) * (C z*D z)))) z)
    (hc : HasDerivAt C (I * (c * C z + y * (g*A z*B z * conj (D z)))) z)
    (hd : HasDerivAt D (I * (d * D z + v * (g*A z*B z * conj (C z)))) z) :
    let r := 2*(g*A z*B z * conj (C z*D z)).im
    HasDerivAt (fun t => ‖A t‖^2) (w*r) z ∧
    HasDerivAt (fun t => ‖B t‖^2) (x*r) z ∧
    HasDerivAt (fun t => ‖C t‖^2) (-y*r) z ∧
    HasDerivAt (fun t => ‖D t‖^2) (-v*r) z ∧
    HasDerivAt (fun t => ‖A t‖^2 + ‖B t‖^2 + ‖C t‖^2 + ‖D t‖^2) 0 z := by
  have ha' := power_rate A z w a _ ha
  have hb' := power_rate B z x b _ hb
  have hc' := power_rate C z y c _ hc
  have hd' := power_rate D z v d _ hd
  let t := g*A z*B z * conj (C z*D z)
  rw [show conj (g*B z) * (C z*D z) * conj (A z) = conj t by
    simp only [t, map_mul, starRingEnd_self_apply]; ring, Complex.conj_im] at ha'
  rw [show conj (g*A z) * (C z*D z) * conj (B z) = conj t by
    simp only [t, map_mul, starRingEnd_self_apply]; ring, Complex.conj_im] at hb'
  rw [show g*A z*B z * conj (D z) * conj (C z) = t by
    simp only [t, map_mul]; ring] at hc'
  rw [show g*A z*B z * conj (C z) * conj (D z) = t by
    simp only [t, map_mul]; ring] at hd'
  dsimp only
  refine ⟨ha'.congr_deriv ?_, hb'.congr_deriv ?_, hc'.congr_deriv ?_, hd'.congr_deriv ?_,
    (((ha'.add hb').add hc').add hd').congr_deriv ?_⟩
  · unfold t; ring
  · unfold t; ring
  · unfold t; ring
  · unfold t; ring
  · rw [show w = y+v-x from eq_sub_of_add_eq hs]; ring

/-- A degenerate pump supplies two photons per pair. With pump weight
one and signal weight w, the signal power change is −w/2 times the
pump power change. This holds also for a nonzero idler seed U. -/
theorem degenerate_balance (P S : ℝ → ℂ) (U g : ℂ) (z a b w : ℝ)
    (hp : HasDerivAt P (I * (a * P z + 2 * (conj (g*P z) * S z * U))) z)
    (hs : HasDerivAt S (I * (b * S z + w * (g * P z^2 * conj U))) z) :
    HasDerivAt (fun t => w * ‖P t‖^2 + 2 * ‖S t‖^2) 0 z := by
  have p := power_rate P z 2 a (conj (g*P z)*S z*U) (by simpa using hp)
  have s := power_rate S z w b _ hs
  rw [show conj (g*P z)*S z*U*conj (P z) = conj (g * P z^2 * conj U * conj (S z)) by
    simp only [map_mul, map_pow, starRingEnd_self_apply]; ring, Complex.conj_im] at p
  exact ((p.const_mul w).add (s.const_mul 2)).congr_deriv (by ring)

end PhyslibElectromagnetism.Kerr
