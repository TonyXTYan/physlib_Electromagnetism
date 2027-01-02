/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MetricDensity
public import PhyslibElectromagnetism.Curved.Fluid
public import Mathlib.Tactic.LinearCombination

/-!
# Coordinate work of the metric from variation

Use the (−,+,+,+) coordinate convention, Gaussian charge and G = c = 1.
The metric may depend on all four coordinates. We polarise the rank-one
metric tests in `hilbert_stress` and evaluate them on the derivative of
the inverse metric. This turns the coordinate term in the Maxwell balance
into the contraction −√(−g) Tₐᵦ ∂ⱼgᵃᵇ / 2 with the same stress tensor as
in the Einstein equation. The mixed field density used in `Balance`
contains an additional 4π.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open GeneralRelativity SpaceTime Finset Filter Topology

private def square (v : Form) : Tensor := fun i j => v i * v j

private def contract (T : Tensor) : Tensor →ₗ[ℝ] ℝ where
  toFun D := ∑ i, ∑ j, D i j * T i j
  map_add' _ _ := by simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

private theorem polarise (L : Tensor →ₗ[ℝ] ℝ) (D : Tensor) (hd : ∀ i j, D i j = D j i)
    (h : ∀ v, L (square v) = 0) : L D = 0 := by
  let b (i : Idx) : Form := fun a => if a = i then 1 else 0
  let e (i j : Idx) : Tensor := fun a k => b i a * b j k
  have antisym (i j : Idx) : L (e i j) = -L (e j i) := by
    have eq : square (b i + b j) = square (b i) + square (b j) + (e i j + e j i) := by
      funext a k
      simp only [square, e, Pi.add_apply]
      ring
    have hz := h (b i + b j)
    rw [eq, map_add, map_add, map_add, h, h, zero_add, zero_add] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have expand : D = ∑ i, ∑ j, D i j • e i j := by
    funext a k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, b]
    rw [sum_eq_single a, sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have opposite : L D = -L D := by
    rw [expand]
    simp only [map_sum, map_smul, smul_eq_mul, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hd j i, antisym j i, mul_neg]
  linarith only [opposite]

/-- Source-free Lagrangian as a function of the inverse metric with the
two-form held fixed. -/
def fieldAction (F B : Tensor) : ℝ := lagrangian (measureFactor B) B F 0

/-- Differentiability of the metric-dependent action density at any inverse
metric with negative determinant, with the field components held fixed. -/
theorem action_diff {B : Tensor} (h : (Matrix.of B).det < 0) (F : Tensor) :
    DifferentiableAt ℝ (fieldAction F) B := by
  have e (i j : Idx) : DifferentiableAt ℝ (fun A : Tensor => A i j) B :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (show DifferentiableAt ℝ (fun A : Tensor => A) B from differentiableAt_id) i) j
  have di : DifferentiableAt ℝ (fun A => invariant A F) B := by
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((e i a).mul (e j b)).mul_const (F a b))).const_mul (F i j)
  change DifferentiableAt ℝ (fun B => fieldAction F B) B
  simp only [fieldAction, lagrangian, div_eq_mul_inv]
  exact (volume_diff h).mul ((di.mul_const _).const_sub 0)

/-- The derivative of the field Lagrangian in every symmetric inverse
metric direction, by polarisation of the rank-one tests. -/
theorem hilbert_direction {B F : Tensor} (h : (Matrix.of B).det < 0)
    (hs : ∀ i j, F i j = -F j i) (D : Tensor) (hd : ∀ i j, D i j = D j i) :
    fderiv ℝ (fieldAction F) B D = -measureFactor B / 2 *
      ∑ i, ∑ j, D i j * stress (covariant B) B F i j := by
  let L := (fderiv ℝ (fieldAction F) B).toLinearMap -
    (-measureFactor B / 2) • contract (stress (covariant B) B F)
  apply sub_eq_zero.mp
  change L D = 0
  apply polarise L D hd
  intro v
  have ha : HasDerivAt (fun s : ℝ => B + s • square v) (square v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (square v)).const_add B
  have hf : HasFDerivAt (fieldAction F) (fderiv ℝ (fieldAction F) B)
      ((fun s : ℝ => B + s • square v) 0) := by
    simpa using (action_diff h F).hasFDerivAt
  apply sub_eq_zero.mpr
  have hc := HasFDerivAt.comp_hasDerivAt (l := fieldAction F)
    (l' := fderiv ℝ (fieldAction F) B) 0 hf ha
  exact hc.unique (hilbert_stress B F v h hs)

variable {C : CoordinateMetric 3} {x : SpaceTime 3}

/-- The metric work per unit invariant volume, for a covariant stress T.
In a cyclic coordinate this component is zero. -/
def work (C : CoordinateMetric 3) (x : SpaceTime 3) (T : Tensor) (j : Idx) : ℝ :=
  -(∑ a, ∑ b, ∂_ j (fun y => C.ginvComp y a b) x * T a b) / 2

private theorem diff_component (h : Regular C x) (j i a : Idx) :
    fderiv ℝ C.ginvComp x (Lorentz.Vector.basis j) i a =
    ∂_ j (fun y => C.ginvComp y i a) x := by
  rw [SpaceTime.deriv, fderiv_apply (differentiableAt_pi.mp h.diff_tensor i),
    fderiv_apply h.diff_tensor]
  rfl

/-- Metric work on an isotropic unit pressure equals the logarithmic
derivative of the coordinate volume. -/
theorem volume_work (h : Regular C x) (j : Idx) :
    weight C x * work C x (C.gComp x) j = ∂_ j (weight C) x := by
  change _ = fderiv ℝ (measureFactor ∘ C.ginvComp) x (Lorentz.Vector.basis j)
  rw [fderiv_comp x (volume_diff h.negative) h.diff_tensor, ContinuousLinearMap.comp_apply,
    volume_variation h.negative, h.inverse]
  simp only [diff_component h, weight, work]
  conv_rhs => enter [2, 2, i, 2, k, 2]; rw [C.gComp_symm x k i]
  ring

/-- Differentiate the local action along the coordinate-dependent metric. -/
theorem work_frozen (h : Regular C x) (F : Tensor) (hs : ∀ i j, F i j = -F j i)
    (j : Idx) :
    ∂_ j (fun y => fieldAction F (C.ginvComp y)) x =
      weight C x * work C x (stress (C.gComp x) (C.ginvComp x) F) j := by
  have symm (i a : Idx) : fderiv ℝ C.ginvComp x (Lorentz.Vector.basis j) i a =
      fderiv ℝ C.ginvComp x (Lorentz.Vector.basis j) a i := by
    rw [diff_component h, diff_component h]
    apply deriv_congr_nhds
    filter_upwards [h.interior] with y hy
    exact C.ginvComp_symm hy i a
  change fderiv ℝ (fieldAction F ∘ C.ginvComp) x (Lorentz.Vector.basis j) = _
  rw [fderiv_comp x (action_diff h.negative F) h.diff_tensor, ContinuousLinearMap.comp_apply,
    hilbert_direction h.negative hs _ symm, h.inverse]
  simp only [diff_component h, weight, work]
  ring

private def mapCoeff (C : CoordinateMetric 3) (i k a b : Idx) (y : SpaceTime 3) :=
  weight C y * C.ginvComp y i a * C.ginvComp y k b

private theorem coeff_diff (h : Regular C x) (i k a b : Idx) :
    DifferentiableAt ℝ (mapCoeff C i k a b) x :=
  (h.diff_weight.mul (h.diff_inv i a)).mul (h.diff_inv k b)

private theorem expand_flux (C : CoordinateMetric 3) (F : SpaceTime 3 → Tensor)
    (i k : Idx) :
    (fun y => flux (weight C) C.ginvComp F y i k) =
      fun y => ∑ a, ∑ b, mapCoeff C i k a b y * F y a b := by
  funext y
  simp only [flux, raise, mapCoeff, mul_sum, mul_assoc]

private theorem frozen_diff (h : Regular C x) (P : Tensor) (i k : Idx) :
    DifferentiableAt ℝ (fun y => flux (weight C) C.ginvComp (fun _ => P) y i k) x := by
  rw [expand_flux C _ i k]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (coeff_diff h i k a b).mul_const _

variable {F : SpaceTime 3 → Tensor}

private theorem flux_deriv (h : Regular C x)
    (df : ∀ i k, DifferentiableAt ℝ (fun y => F y i k) x) (j i k : Idx) :
    ∂_ j (fun y => flux (weight C) C.ginvComp F y i k) x =
      ∂_ j (fun y => flux (weight C) C.ginvComp (fun _ => F x) y i k) x +
      weight C x * raise (C.ginvComp x) (fun a b => ∂_ j (fun y => F y a b) x) i k := by
  let L := mapCoeff C i k
  let D : SpaceTime 3 → Tensor := fun _ a b => ∂_ j (fun y => F y a b) x
  have e : (∑ a, ∑ b, L a b x * D x a b) = weight C x * raise (C.ginvComp x) (D x) i k :=
    congrFun (expand_flux C D i k).symm x
  rw [expand_flux C F, expand_flux C (fun _ => F x), ← e]
  have calc_row (P : SpaceTime 3 → Tensor) (d : ∀ a b, DifferentiableAt ℝ (fun y => P y a b) x) :
      ∂_ j (fun y => ∑ a, ∑ b, L a b y * P y a b) x =
        ∑ a, ∑ b, (∂_ j (L a b) x * P x a b + L a b x * ∂_ j (fun y => P y a b) x) := by
    have hd (a b : Idx) : DifferentiableAt ℝ (fun y => L a b y * P y a b) x :=
      (coeff_diff h i k a b).mul (d a b)
    rw [deriv_sum_at j (fun a y => ∑ b, L a b y * P y a b)
      (fun a => DifferentiableAt.fun_sum fun b _ => hd a b)]
    refine sum_congr rfl fun a _ => ?_
    rw [deriv_sum_at j _ (hd a)]
    exact sum_congr rfl fun b _ => deriv_mul_at j (coeff_diff h i k a b) (d a b)
  rw [calc_row F df, calc_row (fun _ => F x) (fun _ _ => differentiableAt_const _)]
  simp only [deriv_const_at, mul_zero, add_zero, D, sum_add_distrib]

private theorem symmetric_raise (h : Regular C x) (P Q : Tensor) :
    (∑ i, ∑ k, weight C x * raise (C.ginvComp x) P i k * Q i k) =
      ∑ i, ∑ k, weight C x * raise (C.ginvComp x) Q i k * P i k := by
  let L (T V : Tensor) (a b : Idx × Idx) := weight C x *
    (C.ginvComp x a.1 b.1 * C.ginvComp x a.2 b.2 * T b.1 b.2) * V a.1 a.2
  have e (T V : Tensor) :
      (∑ i, ∑ k, weight C x * raise (C.ginvComp x) T i k * V i k) =
        ∑ a, ∑ b, L T V a b := by
    simp only [raise, Fintype.sum_prod_type, L, sum_mul, mul_sum]
  rw [e, e, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold L
  rw [C.ginvComp_symm h.mem a.1 b.1, C.ginvComp_symm h.mem a.2 b.2]
  ring

private theorem frozen_sum (h : Regular C x) (P : Tensor) (hs : ∀ i j, P i j = -P j i)
    (j : Idx) :
    (∑ i, ∑ k, ∂_ j (fun y => flux (weight C) C.ginvComp (fun _ => P) y i k) x * P i k) =
    -(16 * Real.pi) * (weight C x * work C x (stress (C.gComp x) (C.ginvComp x) P) j) := by
  let Z (i k : Idx) (y : SpaceTime 3) := flux (weight C) C.ginvComp (fun _ => P) y i k
  let V (i : Idx) (y : SpaceTime 3) := ∑ k, Z i k y * P i k
  let u (y : SpaceTime 3) := ∑ i, V i y
  have e : u = fun y => -(16 * Real.pi) * fieldAction P (C.ginvComp y) := by
    funext y
    have a : u y = weight C y * invariant (C.ginvComp y) P := by
      simp only [u, V, Z, flux, invariant, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [a]
    unfold fieldAction lagrangian weight
    field_simp
    ring
  have du : ∂_ j u x =
      ∑ i, ∑ k, ∂_ j (Z i k) x * P i k := by
    have d (i k : Idx) : DifferentiableAt ℝ (fun y => Z i k y * P i k) x :=
      (frozen_diff h P i k).mul_const _
    unfold u
    rw [deriv_sum_at j V (fun i => DifferentiableAt.fun_sum fun k _ => d i k)]
    refine sum_congr rfl fun i _ => ?_
    unfold V
    rw [deriv_sum_at j _ (d i)]
    refine sum_congr rfl fun k _ => ?_
    rw [deriv_mul_at j (frozen_diff h P i k) (differentiableAt_const _), deriv_const_at,
      mul_zero, add_zero]
  have da : DifferentiableAt ℝ (fun y => fieldAction P (C.ginvComp y)) x :=
    (action_diff h.negative P).comp x h.diff_tensor
  rw [e, deriv_const_mul_at _ _ da, work_frozen h P hs] at du
  exact du.symm

/-- In any regular metric, including time-dependent and non-diagonal
metrics, all field-gradient terms cancel out of the geometric work. -/
theorem metric_work (h : Regular C x) (hs : ∀ a b, F x a b = -F x b a)
    (df : ∀ i k, DifferentiableAt ℝ (fun y => F y i k) x) (j : Idx) :
    geometryWork (flux (weight C) C.ginvComp F) F x j =
      4 * Real.pi * weight C x * work C x (stress (C.gComp x) (C.ginvComp x) (F x)) j := by
  unfold geometryWork
  simp only [flux_deriv h df, add_mul, sum_add_distrib]
  rw [frozen_sum h (F x) hs]
  let D : Tensor := fun i k => ∂_ j (fun y => F y i k) x
  have e := symmetric_raise h (F x) D
  unfold D at e
  unfold flux
  rw [e]
  ring


end PhyslibElectromagnetism.Curved.Gravity
