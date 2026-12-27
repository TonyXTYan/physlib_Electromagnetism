/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Time reversal and energy in a dielectric Bloch expansion

Take a real positive periodic relative permittivity, unit relative
permeability, invariance along z and exp(+iωt). Each basis function is
exp(−i(k+G)·r) with x,y the components of k+G in units 2π/a for period
a in metres. The dimensionless eigenvalue is λ = (a f / c)².

For TE use longitudinal H and the dot-product stiffness below with the
convolution matrix of 1/ε. For TM use longitudinal E, the identity in
the stiffness and the convolution matrix of ε on the right. A real
material gives conjugate Fourier coefficients at opposite reciprocal
vectors even when its geometry has no inversion symmetry. These results
apply to a finite reciprocal set closed under inversion.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Photonic

open scoped ComplexConjugate
open Finset

variable {ι : Type*} [Fintype ι]

/-- Multiplication by a periodic coefficient in the retained Fourier basis. -/
def applyCell (A : ι → ι → ℂ) (v : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, A i j * v j

/-- Weak-form stiffness with dimensionless shifted wavevector components. -/
def stiffness (A : ι → ι → ℂ) (x y : ι → ℝ) (i j : ι) : ℂ :=
  ((x i*x j + y i*y j : ℝ) : ℂ) * A i j

/-- A nonzero mode of the finite Maxwell pencil. -/
def mode (A B : ι → ι → ℂ) (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ i, applyCell (stiffness A x y) v i = (lam : ℂ) * applyCell B v i

private theorem reverse_cell (s : ι ≃ ι) (A : ι → ι → ℂ)
    (h : ∀ i j, A (s i) (s j) = conj (A i j)) (v : ι → ℂ) (i : ι) :
    applyCell A (fun j => conj (v (s j))) i = conj (applyCell A v (s i)) := by
  unfold applyCell
  rw [map_sum]
  refine Fintype.sum_equiv s _ _ fun j => ?_
  rw [map_mul, h, starRingEnd_self_apply]

/-- Reversing k and G and conjugating the amplitudes preserves a TE or
TM eigenvalue. The permutation s pairs opposite reciprocal vectors.
Both shifted components at −k are minus those of the paired basis at k. -/
theorem reverse_mode (s : ι ≃ ι) (A B : ι → ι → ℂ)
    (hA : ∀ i j, A (s i) (s j) = conj (A i j))
    (hB : ∀ i j, B (s i) (s j) = conj (B i j))
    (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ) (hv : mode A B x y lam v) :
    mode A B (fun i => -x (s i)) (fun i => -y (s i)) lam
      (fun i => conj (v (s i))) := by
  constructor
  · intro h
    apply hv.1
    funext i
    simpa using congrFun h (s.symm i)
  · intro i
    rw [reverse_cell s B hB]
    rw [← Complex.conj_ofReal lam, ← map_mul, ← hv.2]
    unfold applyCell
    rw [map_sum]
    refine Fintype.sum_equiv s _ _ fun j => ?_
    simp [stiffness, hA]

/-- A strictly positive cell form on retained fields, as obtained by
integrating ε or 1/ε times the squared magnitude of a Fourier sum. -/
def positiveCell (A : ι → ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, v ≠ 0 → 0 < ∑ i, (conj (v i) * applyCell A v i).re

private theorem nonneg (A : ι → ι → ℂ) (h : positiveCell A) (v : ι → ℂ) :
    0 ≤ ∑ i, (conj (v i) * applyCell A v i).re := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (h v hv).le

/-- The two gradient energies add to the stiffness form. -/
theorem gradient_energy (A : ι → ι → ℂ) (x y : ι → ℝ) (v : ι → ℂ) :
    let u := fun i => (x i : ℂ) * v i
    let w := fun i => (y i : ℂ) * v i
    ∑ i, (conj (v i) * applyCell (stiffness A x y) v i).re =
      (∑ i, (conj (u i) * applyCell A u i).re) +
      ∑ i, (conj (w i) * applyCell A w i).re := by
  dsimp only
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.add_re]
  congr 1
  simp only [applyCell, stiffness, Complex.ofReal_add, Complex.ofReal_mul,
    map_mul, Complex.conj_ofReal, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Positive cell forms force a nonnegative squared frequency. A shifted
wavevector may vanish at Γ, so zero is allowed. -/
theorem frequency_nonneg (A B : ι → ι → ℂ) (hA : positiveCell A) (hB : positiveCell B)
    (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ) (hv : mode A B x y lam v) :
    0 ≤ lam := by
  have h : 0 ≤ ∑ i, (conj (v i) * applyCell (stiffness A x y) v i).re := by
    rw [gradient_energy]
    exact add_nonneg (nonneg A hA _) (nonneg A hA _)
  simp only [hv.2, mul_left_comm (conj (v _)) (lam : ℂ), Complex.re_ofReal_mul,
    ← mul_sum] at h
  exact nonneg_of_mul_nonneg_left h (hB v hv.1)

end PhyslibElectromagnetism.Photonic
