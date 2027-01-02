/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Hilbert
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Variation and compatibility of the metric density

In a four-dimensional chart of signature (−,+,+,+), with G = c = 1,
B denotes the inverse metric and w = 1/√(−det B). Compute the full
differential of w by testing individual matrix entries, then combine
it with Physlib's metric compatibility to differentiate w B. This is
the step needed to extract a boundary term from the variation of Ricci.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity

open GeneralRelativity Finset
open scoped SpaceTime Topology

private def entry (i j : Idx) : Tensor := fun a b =>
  (if a = i then 1 else 0) * (if b = j then 1 else 0)

private theorem det_entry {B : Tensor} (h : (Matrix.of B).det < 0) (i j : Idx) (s : ℝ) :
    (Matrix.of (B + s • entry i j)).det =
      (Matrix.of B).det * (1 + s * covariant B j i) := by
  let U : Form := fun a => if a = i then 1 else 0
  let V : Form := fun b => if b = j then s else 0
  have e : Matrix.of (B + s • entry i j) =
      Matrix.of B + Matrix.replicateCol Unit U * Matrix.replicateRow Unit V := by
    ext a b
    simp [Matrix.mul_apply, U, V, entry, ite_mul, mul_ite]
  rw [e, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.ne),
    Matrix.det_unique (n := Unit)]
  simp [Matrix.mul_apply, U, V, covariant, ite_mul, mul_ite]

private theorem vary_entry {B : Tensor} (h : (Matrix.of B).det < 0) (i j : Idx) :
    HasDerivAt (fun s : ℝ => measureFactor (B + s • entry i j))
      (-measureFactor B * covariant B j i / 2) 0 := by
  let d := -(Matrix.of B).det
  let q := covariant B j i
  have hd : 0 < d := neg_pos.mpr h
  have h1 : HasDerivAt (fun s => d * (1 + s * q)) (d * q) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const q).const_add 1).const_mul d
  have hs := h1.sqrt (by simpa using hd.ne')
  have hi := hs.inv (by simpa using (Real.sqrt_pos.mpr hd).ne')
  simp only [measureFactor, det_entry h, ← neg_mul]
  change HasDerivAt (fun s => (Real.sqrt (d * (1 + s * q)))⁻¹)
    (-(Real.sqrt d)⁻¹ * q / 2) 0
  simp only [zero_mul, add_zero, mul_one, Pi.inv_def, Real.sq_sqrt hd.le] at hi
  convert hi using 1
  field_simp

/-- Differentiability of the volume as a function of all sixteen
components, including directions outside the symmetric subspace. -/
theorem volume_diff {B : Tensor} (h : (Matrix.of B).det < 0) :
    DifferentiableAt ℝ measureFactor B := by
  have hd : DifferentiableAt ℝ (fun A : Tensor => (Matrix.of A).det) B :=
    DifferentiableAt.matrix_det (M := fun A : Tensor => Matrix.of A)
      (fun i j => differentiableAt_pi.mp (differentiableAt_pi.mp
        (show DifferentiableAt ℝ (fun A : Tensor => A) B from differentiableAt_id) i) j)
  exact (hd.neg.sqrt (neg_pos.mpr h).ne').inv (Real.sqrt_pos.mpr (neg_pos.mpr h)).ne'

/-- Jacobi's variation formula for the metric volume. No diagonal
form or rank restriction on the perturbation is needed. -/
theorem volume_variation {B : Tensor} (h : (Matrix.of B).det < 0) (D : Tensor) :
    fderiv ℝ measureFactor B D =
      -measureFactor B / 2 * ∑ i, ∑ j, D i j * covariant B j i := by
  have hv (i j : Idx) : fderiv ℝ measureFactor B (entry i j) =
      -measureFactor B * covariant B j i / 2 := by
    have ha : HasDerivAt (fun s : ℝ => B + s • entry i j) (entry i j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (entry i j)).const_add B
    have hd : HasFDerivAt measureFactor (fderiv ℝ measureFactor B)
        ((fun s : ℝ => B + s • entry i j) 0) := by simpa using (volume_diff h).hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (l := measureFactor) (l' := fderiv ℝ measureFactor B) 0 hd ha
    exact (vary_entry h i j).unique hc |>.symm
  have e : D = ∑ i, ∑ j, D i j • entry i j := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry]
    rw [sum_eq_single a, sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  conv => lhs; rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, hv, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Regularity at a single event. Every chart derivative used below
depends only on the metric in the given neighbourhood. -/
structure Regular (C : CoordinateMetric 3) (x : SpaceTime 3) : Prop where
  interior : C.domain ∈ 𝓝 x
  smooth (i j : Idx) : ContDiffAt ℝ 2 (fun y => C.gComp y i j) x
  negative : (Matrix.of (C.ginvComp x)).det < 0

/-- Coordinate volume density. -/
def weight (C : CoordinateMetric 3) (x : SpaceTime 3) := measureFactor (C.ginvComp x)

/-- Inverse metric multiplied by the volume density. -/
def weighted (C : CoordinateMetric 3) (x : SpaceTime 3) (i j : Idx) :=
  weight C x * C.ginvComp x i j

namespace Regular

variable {C : CoordinateMetric 3} {x : SpaceTime 3} (h : Regular C x)
include h

/-- A regular event belongs to the coordinate domain. -/
theorem mem : x ∈ C.domain := mem_of_mem_nhds h.interior

/-- The volume density is strictly positive at a regular event. -/
theorem positive : 0 < weight C x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr h.negative))

/-- Inverting the contravariant component matrix recovers the covariant metric. -/
theorem inverse : covariant (C.ginvComp x) = C.gComp x := by
  have e := Matrix.inv_eq_right_inv (C.ginvMatrix_mul_gMatrix h.mem)
  exact congrArg (fun m : Matrix Idx Idx ℝ => fun i j => m i j) e

/-- Each covariant metric component is differentiable at a regular event. -/
theorem diff_g (i j : Idx) : DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
  (h.smooth i j).differentiableAt (by decide)

/-- Each inverse metric component is differentiable at a regular event. -/
theorem diff_inv (i j : Idx) : DifferentiableAt ℝ (fun y => C.ginvComp y i j) x :=
  C.ginvComp_differentiableAt h.interior h.diff_g i j

/-- The entire inverse metric array is differentiable as a single map. -/
theorem diff_tensor : DifferentiableAt ℝ C.ginvComp x :=
  differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h.diff_inv i)

/-- The negative determinant condition ensures differentiability of the volume density. -/
theorem diff_weight : DifferentiableAt ℝ (weight C) x :=
  (volume_diff h.negative).comp x h.diff_tensor

/-- Each component of the densitised inverse metric is differentiable. -/
theorem diff_weighted (i j : Idx) : DifferentiableAt ℝ (fun y => weighted C y i j) x :=
  h.diff_weight.mul (h.diff_inv i j)

/-- Metric compatibility with both indices raised. -/
theorem inverse_compatibility (k i j : Idx) :
    ∂_ k (fun y => C.ginvComp y i j) x =
    -((∑ a, C.ginvComp x i a * C.christoffel x j k a) +
      ∑ a, C.ginvComp x a j * C.christoffel x i k a) := by
  rw [C.deriv_ginvComp h.interior h.diff_g]
  simp only [C.metric_compatibility h.mem, mul_add, sum_add_distrib]
  congr 2
  · refine sum_congr rfl fun r _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    have e (a : Idx) :
        (∑ n, C.ginvComp x i r * C.ginvComp x n j *
          (C.christoffel x a k r * C.gComp x a n)) =
        C.ginvComp x i r * C.christoffel x a k r * (if a = j then 1 else 0) := by
      rw [← C.sum_g_mul_ginv h.mem, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  · rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    have e (a : Idx) :
        (∑ r, C.ginvComp x i r * C.ginvComp x n j *
          (C.christoffel x a k n * C.gComp x r a)) =
        C.ginvComp x n j * C.christoffel x a k n * (if i = a then 1 else 0) := by
      rw [← C.sum_ginv_mul_g h.mem, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem trace_inverse (k : Idx) :
    (∑ i, ∑ j, ∂_ k (fun y => C.ginvComp y i j) x * C.gComp x j i) =
      -2 * ∑ a, C.christoffel x a k a := by
  have e₁ (j a : Idx) :
      (∑ i, C.ginvComp x i a * C.christoffel x j k a * C.gComp x j i) =
      C.christoffel x j k a * (if j = a then 1 else 0) := by
    rw [← C.sum_g_mul_ginv h.mem, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have e₂ (i a : Idx) :
      (∑ j, C.ginvComp x a j * C.christoffel x i k a * C.gComp x j i) =
      C.christoffel x i k a * (if a = i then 1 else 0) := by
    rw [← C.sum_ginv_mul_g h.mem, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [h.inverse_compatibility, neg_mul, add_mul, sum_mul,
    sum_neg_distrib, sum_add_distrib, neg_inj, two_mul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [e₁, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [e₂, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The derivative of the volume density equals the trace of the
Levi-Civita connection times the density. -/
theorem weight_deriv (k : Idx) :
    ∂_ k (weight C) x = weight C x * ∑ a, C.christoffel x a k a := by
  have de (i j : Idx) : fderiv ℝ C.ginvComp x (Lorentz.Vector.basis k) i j =
      ∂_ k (fun y => C.ginvComp y i j) x := by
    rw [SpaceTime.deriv, fderiv_apply (differentiableAt_pi.mp h.diff_tensor i),
      fderiv_apply h.diff_tensor]
    rfl
  change fderiv ℝ (measureFactor ∘ C.ginvComp) x (Lorentz.Vector.basis k) = _
  rw [fderiv_comp x (volume_diff h.negative) h.diff_tensor, ContinuousLinearMap.comp_apply,
    volume_variation h.negative, h.inverse]
  simp only [de, h.trace_inverse, weight]
  ring

/-- Compatibility law for the densitised inverse metric, including
the extra positive connection trace of a density of weight one. -/
theorem weighted_deriv (k i j : Idx) :
    ∂_ k (fun y => weighted C y i j) x =
      ∑ a, (weighted C x i j * C.christoffel x a k a -
        weighted C x i a * C.christoffel x j k a -
        weighted C x a j * C.christoffel x i k a) := by
  unfold weighted
  rw [SpaceTime.deriv_mul_at _ h.diff_weight (h.diff_inv i j),
    h.weight_deriv, h.inverse_compatibility]
  rw [mul_right_comm (weight C x) _ (C.ginvComp x i j)]
  simp only [mul_sum, sum_sub_distrib, mul_neg, mul_add, mul_assoc]
  ring

end Regular
end PhyslibElectromagnetism.Curved.Gravity
