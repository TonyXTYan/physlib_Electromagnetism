/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring

/-!
# Normal power in a Fourier expansion of a lossless grating

Use exp(+iωt) and orthonormal lateral harmonics with the same Bloch
wavenumber. Distances z are in metres. F and G are the Fourier components
of (Eᵧ,−Z₀Hₓ) for TE or (Z₀Hᵧ,Eₓ) for TM, in V/m. The mean normal flux
averaged over a period is the sum of their real inner products divided by
2Z₀. A and B include k₀ and have units m⁻¹. In a lossless source-free
layer both are Hermitian, even for a laterally shifted pattern. Only
differentiability at the stated axial position is required.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Grating
open Finset Complex
open scoped ComplexConjugate RealInnerProductSpace

variable {n : ℕ}

/-- A Hermitian matrix does no real work when multiplied by −i.
The diagonal is real and the two cross terms cancel for each pair. -/
theorem zero_work (A : Fin n → Fin n → ℂ)
    (h : ∀ i j, A j i = conj (A i j)) (f : Fin n → ℂ) :
    ∑ i, ⟪f i, -I * ∑ j, A i j * f j⟫ = 0 := by
  simp only [Finset.mul_sum, inner_sum]
  let g := fun i j => ⟪f i, -I * (A i j * f j)⟫
  have op (i j : Fin n) : g i j = -g j i := by
    dsimp only [g]
    rw [h i j]
    simp only [Complex.inner,
      mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]
    ring
  change ∑ i, ∑ j, g i j = 0
  have hz : ∑ i, ∑ j, g i j = -(∑ i, ∑ j, g i j) := by
    calc
      _ = ∑ i, ∑ j, -g j i := sum_congr rfl fun i _ => sum_congr rfl fun j _ => op i j
      _ = _ := by rw [sum_comm]; simp only [sum_neg_distrib]
  exact eq_zero_of_neg_eq hz.symm

/-- The local derivative of period-averaged axial flux vanishes for
the coupled Fourier equations F′ = −i B G and G′ = −i A F. -/
theorem flux_rate (A B : Fin n → Fin n → ℂ)
    (ha : ∀ i j, A j i = conj (A i j)) (hb : ∀ i j, B j i = conj (B i j))
    (F G : Fin n → ℝ → ℂ) (z : ℝ)
    (hf : ∀ i, HasDerivAt (F i) (-I * ∑ j, B i j * G j z) z)
    (hg : ∀ i, HasDerivAt (G i) (-I * ∑ j, A i j * F j z) z) :
    HasDerivAt (fun s => ∑ i, ⟪F i s, G i s⟫) 0 z := by
  refine (HasDerivAt.fun_sum (u := univ)
    (fun i _ => (hf i).inner ℝ (hg i))).congr_deriv ?_
  rw [sum_add_distrib, zero_work A ha (fun i => F i z)]
  simp_rw [real_inner_comm (G _ z)]
  rw [zero_work B hb (fun i => G i z), add_zero]

/-- An isolated outgoing harmonic of admittance Y contributes its
real admittance times the squared amplitude. Purely evanescent and
grazing outgoing orders carry zero real normal power. -/
theorem order_flux (a Y : ℂ) :
    ⟪a, Y * a⟫ = Y.re * Complex.normSq a := by
  simp only [Complex.inner,
    mul_re, mul_im, conj_re, conj_im, normSq_apply]
  ring

end PhyslibElectromagnetism.Grating
