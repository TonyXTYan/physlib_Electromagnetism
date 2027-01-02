/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.AxisOverlap
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Analytic transition and determinant on the hemisphere disks

The disk Jacobian has determinant −u. This explains the factor 1/u²
in the metric determinant. At the pole use the central value directly.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating Charged
open Ingoing (frame sum4)
open Filter
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "X₂" => (Sum.inr 1 : Idx)
local notation "Y₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

/-- The forward transition is analytic throughout the angular
overlap. There is no choice of an azimuthal cut in this direction. -/
theorem diskMap_analytic (hx : offAxis x) (i : Idx) :
    AnalyticAt ℝ (fun z => diskMap z i) x := by
  have c (k : Idx) : AnalyticAt ℝ (fun y : SpaceTime 3 => y k) x :=
    (Lorentz.Vector.coordCLM k).analyticAt x
  have h : AnalyticAt ℝ (fun z : SpaceTime 3 => 1 - z X₂ ^ 2) x :=
    analyticAt_const.sub ((c X₂).pow 2)
  have hr : AnalyticAt ℝ (fun z : SpaceTime 3 => Real.sqrt (1 - z X₂ ^ 2)) x := by
    have lg : AnalyticAt ℝ (fun z : SpaceTime 3 => Real.log (1 - z X₂ ^ 2)) x :=
      (analyticAt_log hx.1).comp (f := fun z : SpaceTime 3 => 1 - z X₂ ^ 2) h
    have he : AnalyticAt ℝ (fun z : SpaceTime 3 => Real.exp (Real.log (1 - z X₂ ^ 2) / 2)) x := by
      apply AnalyticAt.rexp'
      apply AnalyticAt.div lg analyticAt_const
      norm_num
    apply he.congr
    have hp : ∀ᶠ y in 𝓝 x, 0 < 1 - y X₂ ^ 2 :=
      continuousAt_const.eventually_lt h.continuousAt hx.1
    filter_upwards [hp] with y hy
    simp only [← Real.log_sqrt hy.le, Real.exp_log (Real.sqrt_pos.2 hy)]
  fin_cases i
  · exact c V₀
  · exact c U₁
  · exact hr.mul (Real.analyticAt_cos.comp (c Y₃))
  · exact hr.mul (Real.analyticAt_sin.comp (c Y₃))

/-- Unit coordinate vector for the angular chart. -/
def axisBasis (j : Idx) (i : Idx) : ℝ := if i = j then 1 else 0

/-- The Jacobian has the images of the original coordinate vectors
as columns. -/
def diskJacobian (x : SpaceTime 3) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => diskPush x (axisBasis j) i

/-- The sign change between hemispheres is the orientation change
of orthogonal projection. The Jacobian never vanishes on the overlap. -/
theorem disk_jacobian_det (hx : offAxis x) : (diskJacobian x).det = -x X₂ := by
  let e : Idx ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_reindex_self e, Matrix.det_succ_row_zero]
  have e₀ : e.symm 0 = V₀ := by decide
  have e₁ : e.symm 1 = U₁ := by decide
  have e₂ : e.symm 2 = X₂ := by decide
  have e₃ : e.symm 3 = Y₃ := by decide
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, diskJacobian, diskPush, axisBasis,
    e₀, e₁, e₂, e₃, Fin.succAbove]
  have hy := disk_projection hx
  unfold diskSq at hy
  field_simp [hx.1.ne']
  linear_combination -x X₂ * hy

private theorem pair_basis (g : Tensor) (i j : Idx) :
    pair g (axisBasis i) (axisBasis j) = g i j := by
  simp [pair, axisBasis]

/-- Matrix form of the metric pullback. -/
theorem disk_metric_matrix (M : ℝ) (hx : offAxis x) (hs : valid a h x) :
    Matrix.of (bridge M a h x) =
      (diskJacobian x).transpose * Matrix.of (diskMetric M a h (diskMap x)) * diskJacobian x := by
  ext i j
  rw [Matrix.of_apply, ← pair_basis (bridge M a h x) i j, ← disk_pull_metric M hx hs]
  simp only [Matrix.mul_apply, diskJacobian, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul, pair]
  rw [Finset.sum_comm]

private theorem det_projection (H : Simple M a Q h) (hx : offAxis x) (hs : valid a h x) :
    (Matrix.of (diskMetric M a h (diskMap x))).det =
      -((h^2+a^2)/(h-M))^2 * axisScale a h (diskMap x) ^ 2 / heightSq (diskMap x) := by
  rw [height_projection hx, scale_projection _ _ hx, eq_div_iff (pow_ne_zero _ hx.2),
    ← determinant H hs, disk_metric_matrix M hx hs, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, disk_jacobian_det hx]
  ring

/-- Determinant everywhere on either disk, including the centre. -/
theorem disk_determinant (H : Simple M a Q h) (hx : diskValid a h x) :
    (Matrix.of (diskMetric M a h x)).det =
      -((h^2+a^2)/(h-M))^2 * axisScale a h x ^ 2 / heightSq x := by
  by_cases hy : 0 < diskSq x
  · obtain ⟨y,ho,_,rfl⟩ := disk_covered hy hx.1 1 (by norm_num)
    apply det_projection H ho
    exact ⟨by rw [← scale_projection _ _ ho]; exact hx.2, ho.1.ne'⟩
  · unfold diskSq at hy
    have hX : x X₂ = 0 := by nlinarith [sq_nonneg (x Y₃)]
    have hY : x Y₃ = 0 := by nlinarith [sq_nonneg (x X₂)]
    rw [axis_determinant M a h hX hY]
    simp [heightSq, diskSq, hX, hY]

/-- Metric nondegeneracy and analytic regularity for an arbitrary
point of a simple horizon disk with Σ ≠ 0. -/
theorem disk_regular (H : Simple M a Q h) (hx : diskValid a h x) :
    (Matrix.of (diskMetric M a h x)).det < 0 ∧
    ∀ i j, AnalyticAt ℝ (fun y => diskMetric M a h y i j) x ∧
      AnalyticAt ℝ (fun y => diskGauge M a Q h y i) x := by
  refine ⟨?_, disk_analytic H hx⟩
  rw [disk_determinant H hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos
    (sq_pos_of_ne_zero (div_ne_zero H.radius H.slope))) (sq_pos_of_ne_zero hx.2)) hx.1

/-- The electromagnetic two-form itself extends analytically and
satisfies the homogeneous Maxwell equation throughout the disks. -/
theorem disk_faraday (H : Simple M a Q h) (hx : diskValid a h x) :
    closed (field (diskGauge M a Q h)) x ∧
    ∀ i j, AnalyticAt ℝ (fun y => field (diskGauge M a Q h) y i j) x := by
  have hA (i : Idx) := (disk_analytic H hx i i).2
  have d (i j : Idx) :
      AnalyticAt ℝ (fun y => ∂_ i (fun z => diskGauge M a Q h z j) y) x := by
    simp only [SpaceTime.deriv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Lorentz.Vector.basis i)).analyticAt _).comp
      (hA j).fderiv
  exact ⟨bianchi (fun i => (hA i).contDiffAt),fun i j => (d i j).sub (d j i)⟩

end PhyslibElectromagnetism.Curved.Kruskal
