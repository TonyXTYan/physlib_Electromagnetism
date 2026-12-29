/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Variation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Metric variation of the field action

At a fixed event perturb the inverse metric by s v ⊗ v. These tests
determine a symmetric bilinear form by polarisation. The determinant lemma
computes the variation of the volume, so no variation of the determinant
or stress formula is assumed. Index positions and normalisation agree
with the Einstein equation in `Curved.EinsteinMaxwell`.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved

private def twoSlots (B C F : Tensor) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, F i j * (B i a * C j b * F a b)

private theorem swapSlots (B C F : Tensor) (hF : ∀ i j, F i j = -F j i) :
    twoSlots B C F = twoSlots C B F := by
  unfold twoSlots
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hF i j, hF a b]
  ring

private theorem vary_square (B D F : Tensor) (hF : ∀ i j, F i j = -F j i) :
    HasDerivAt (fun s : ℝ => invariant (fun i j => B i j + s * D i j) F)
      (2 * twoSlots D B F) 0 := by
  have he : 2 * twoSlots D B F = twoSlots D B F + twoSlots B D F := by
    rw [swapSlots B D F hF, two_mul]
  rw [he]
  simp only [invariant, raise, twoSlots, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  have hd (i k : Idx) : HasDerivAt (fun s => B i k + s * D i k) (D i k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (D i k)).const_add (B i k)
  simpa [Pi.mul_def, add_mul, mul_add] using
    (((hd i a).mul (hd j b)).mul_const (F a b)).const_mul (F i j)

private theorem reorder (D B F : Tensor) :
    twoSlots D B F =
    ∑ i, ∑ a, D i a * (∑ j, ∑ b, F i j * B j b * F a b) := by
  unfold twoSlots
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- Test a covariant tensor on two copies of the same vector. -/
def quadratic (v : Form) (g : Tensor) : ℝ := ∑ i, ∑ j, v i * v j * g i j

/-- Volume factor in terms of the determinant of the *inverse* metric. -/
def measureFactor (B : Tensor) : ℝ := (Real.sqrt (-(Matrix.of B).det))⁻¹

/-- Recover the covariant components by matrix inversion. -/
def covariant (B : Tensor) (i j : Idx) : ℝ :=
  ((Matrix.of B)⁻¹ : Matrix Idx Idx ℝ) i j

private theorem rank_det (B : Tensor) (v : Form) (s : ℝ)
    (h : (Matrix.of B).det < 0) :
    (Matrix.of fun i j => B i j + s * (v i * v j)).det =
      (Matrix.of B).det * (1 + s * quadratic v (covariant B)) := by
  have he : (Matrix.of fun i j => B i j + s * (v i * v j)) =
      Matrix.of B + Matrix.replicateCol Unit v * Matrix.replicateRow Unit (fun i => s * v i) := by
    ext i j
    simp [Matrix.mul_apply]
    ring
  rw [he, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.ne),
    Matrix.det_unique (n := Unit)]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, quadratic, Finset.sum_mul, Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change s * v i * (covariant B) i j * v j = s * (v i * v j * (covariant B) i j)
  ring

private theorem vary_volume (B : Tensor) (v : Form) (h : (Matrix.of B).det < 0) :
    HasDerivAt (fun s : ℝ => measureFactor (fun i j => B i j + s * (v i * v j)))
      (-measureFactor B * quadratic v (covariant B) / 2) 0 := by
  let d := -(Matrix.of B).det
  let q := quadratic v (covariant B)
  have hd : 0 < d := neg_pos.mpr h
  have h1 : HasDerivAt (fun s => d * (1 + s * q)) (d * q) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const q).const_add 1).const_mul d
  have hs := h1.sqrt (by simpa using hd.ne')
  have hi := hs.inv (by simpa using (Real.sqrt_pos.mpr hd).ne')
  simp only [measureFactor, rank_det B v _ h, ← neg_mul]
  change HasDerivAt (fun s => (Real.sqrt (d * (1 + s * q)))⁻¹)
    (-(Real.sqrt d)⁻¹ * q / 2) 0
  simp only [zero_mul, add_zero, mul_one, Pi.inv_def, Real.sq_sqrt hd.le] at hi
  convert hi using 1
  field_simp

/-- The metric derivative of the source-free Lagrangian density is
−√(−g) Tᵢⱼ vⁱvʲ/2 for every inverse-metric direction v ⊗ v. The
two-form is held fixed. Negative inverse determinant suffices. -/
theorem hilbert_stress (B F : Tensor) (v : Form) (h : (Matrix.of B).det < 0)
    (hF : ∀ i j, F i j = -F j i) :
    HasDerivAt (fun s : ℝ =>
      let Bs := fun i j => B i j + s * (v i * v j)
      lagrangian (measureFactor Bs) Bs F 0)
      (-measureFactor B / 2 * quadratic v (stress (covariant B) B F)) 0 := by
  let g : Tensor := (covariant B)
  let D : Tensor := fun i j => v i * v j
  have ht : quadratic v (stress g B F) =
      (twoSlots D B F - quadratic v g * invariant B F / 4) / (4 * Real.pi) := by
    rw [reorder]
    simp only [quadratic, stress, D, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi := (vary_volume B v h).mul
    (((vary_square B D F hF).div_const (16 * Real.pi)).const_sub 0)
  simp only [Pi.mul_def, zero_mul, add_zero, zero_sub] at hi
  change HasDerivAt _ (-measureFactor B / 2 * quadratic v (stress g B F)) 0
  rw [ht]
  simp only [lagrangian, zero_sub]
  unfold g
  convert hi using 1
  ring

end PhyslibElectromagnetism.Curved
