/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.BoundaryData
public import Mathlib.Analysis.Complex.Basic

/-!
# Two-sided Schwarzschild electromagnetic scattering matrix

At positive real frequency with time dependence exp(−iωt), each rotating
pair represents amplitudes towards decreasing and increasing tortoise
radius. A real transfer matrix of determinant one induces a complex
scattering matrix. Both transmission coefficients coincide, and the
sum of the two output powers equals the sum of the input powers.
Units are G = c = 1 with the phase origin fixed in `Interaction.phase`.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Filter Set Topology
open scoped ComplexConjugate

/-- Coefficient of exp(−iθ) for a complex wave with real and imaginary
rotating data x and y. -/
def inward (x y : ℝ × ℝ) : ℂ := ⟨(x.1-y.2)/2, (y.1+x.2)/2⟩

/-- Coefficient of exp(+iθ) for the same wave. -/
def outward (x y : ℝ × ℝ) : ℂ := ⟨(x.1+y.2)/2, (y.1-x.2)/2⟩

/-- Real quadrature data with amplitudes T inward and B outward. -/
def realData (T B : ℂ) : ℝ × ℝ := (T.re+B.re, T.im-B.im)

/-- Imaginary quadrature data with amplitudes T inward and B outward. -/
def imagData (T B : ℂ) : ℝ × ℝ := (T.im+B.im, B.re-T.re)

/-- The conversion between opposite wave amplitudes and rotating
quadrature data is invertible. -/
theorem amplitudes (T B : ℂ) :
    inward (realData T B) (imagData T B) = T ∧ outward (realData T B) (imagData T B) = B := by
  constructor <;> apply Complex.ext <;> simp only [realData, imagData, inward, outward] <;> ring

/-- Amplitudes determine both radial quadratures. -/
theorem quadratures (x y : ℝ × ℝ) :
    realData (inward x y) (outward x y) = x ∧ imagData (inward x y) (outward x y) = y := by
  constructor <;> ext <;> simp only [realData, imagData, inward, outward] <;> ring

/-- The difference of the outward and inward powers is exactly the
normalised radial current. -/
theorem flux_identity (x y : ℝ × ℝ) :
    Complex.normSq (outward x y) - Complex.normSq (inward x y) = area x y := by
  simp only [Complex.normSq_apply, area, inward, outward]
  ring

namespace Frame
variable {l : ℕ} {M ω : ℝ} (P : Frame l M ω)

/-- Inward-to-inward coefficient of the horizon-to-infinity transfer. -/
def alpha : ℂ := ⟨(P.u.1+P.v.2)/2, (P.u.2-P.v.1)/2⟩

/-- Outward-to-inward coefficient of the horizon-to-infinity transfer. -/
def beta : ℂ := ⟨(P.u.1-P.v.2)/2, (P.u.2+P.v.1)/2⟩

/-- The real transfer matrix acts on travelling waves by conjugate
complex coefficients. -/
theorem transfer_waves (x y : ℝ × ℝ) :
    inward (combine P.u P.v x) (combine P.u P.v y) =
      P.alpha * inward x y + P.beta * outward x y ∧
    outward (combine P.u P.v x) (combine P.u P.v y) =
      conj P.beta * inward x y + conj P.alpha * outward x y := by
  constructor <;> apply Complex.ext <;>
    simp only [inward, outward, combine, alpha, beta, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- The Wronskian gives the indefinite unitary identity. -/
theorem unitary_transfer (hM : 0 < M) :
    Complex.normSq P.alpha - Complex.normSq P.beta = 1 := by
  rw [← P.determinant hM]
  simp only [Complex.normSq_apply, area, alpha, beta]
  ring

/-- The denominator of the scattering problem never vanishes at
positive real frequency. -/
theorem alpha_ne (hM : 0 < M) : P.alpha ≠ 0 := by
  intro h
  have a := P.unitary_transfer hM
  rw [h, map_zero] at a
  linarith [Complex.normSq_nonneg P.beta]

/-- Transmission is the same in either direction, in the chosen
normalisation. -/
def transmission : ℂ := 1 / P.alpha

/-- Reflection back towards the future horizon. -/
def horizonReflection : ℂ := -P.beta / P.alpha

/-- Reflection back towards spatial infinity. -/
def infinityReflection : ℂ := conj P.beta / P.alpha

/-- Inward amplitude at the horizon for incident amplitudes A from
infinity and B from the horizon. -/
def toHorizon (A B : ℂ) := P.transmission * A + P.horizonReflection * B

/-- Outward amplitude at infinity for the same incident waves. -/
def toInfinity (A B : ℂ) := P.infinityReflection * A + P.transmission * B

/-- Solving the two-channel transfer equations for the two outgoing
amplitudes, with the same transmission for either input. -/
theorem solve (hM : 0 < M) (A B T R : ℂ) :
    (A = P.alpha * T + P.beta * B ∧ R = conj P.beta * T + conj P.alpha * B) ↔
      T = P.toHorizon A B ∧ R = P.toInfinity A B := by
  have α := P.alpha_ne hM
  have d : P.alpha * conj P.alpha - P.beta * conj P.beta = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub, P.unitary_transfer hM]
    simp
  have a : A = P.alpha * P.toHorizon A B + P.beta * B := by
    unfold toHorizon transmission horizonReflection
    field_simp
    ring
  have b : P.toInfinity A B = conj P.beta * P.toHorizon A B + conj P.alpha * B := by
    unfold toHorizon toInfinity transmission horizonReflection infinityReflection
    field_simp
    linear_combination -B * d
  constructor
  · rintro ⟨h, g⟩
    have e := mul_left_cancel₀ α (add_right_cancel (h.symm.trans a))
    exact ⟨e, by rw [g, e, b]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, b⟩

/-- Conservation of total power, including interference between arbitrary
waves incident simultaneously from opposite ends. -/
theorem unitarity (hM : 0 < M) (A B : ℂ) :
    Complex.normSq (P.toHorizon A B) + Complex.normSq (P.toInfinity A B) =
      Complex.normSq A + Complex.normSq B := by
  let x := realData (P.toHorizon A B) B
  let y := imagData (P.toHorizon A B) B
  have hx : inward x y = P.toHorizon A B := (amplitudes _ _).1
  have hy : outward x y = B := (amplitudes _ _).2
  have a := flux_identity x y
  have b := flux_identity (combine P.u P.v x) (combine P.u P.v y)
  have t := P.transfer_waves x y
  have u := (P.solve hM A B _ _).mpr ⟨rfl, rfl⟩
  rw [t.1, t.2, hx, hy, ← u.1, ← u.2] at b
  rw [hx, hy] at a
  have d : area (combine P.u P.v x) (combine P.u P.v y) = area x y := by
    have e := P.determinant hM
    unfold area at e
    simp only [area, combine]
    linear_combination (x.1*y.2 - x.2*y.1) * e
  linarith only [a, b, d]

end Frame

end PhyslibElectromagnetism.Curved.Interaction
