/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastSobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact H² propagation along nonlinear characteristics

For speed data V and Jacobian J, first and second spatial derivatives
are V′/J and V″/J³. The moving-interval H² identity follows by a
change of variables. In particular, before |t|K = 1/2 the norm
squared is bounded by 32 times its initial value.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

open MeasureTheory

variable {V : ℝ → ℝ} {t x ξ δ a b K : ℝ}

/-- Evolved characteristic speed in Eulerian coordinates. -/
def advect (V : ℝ → ℝ) (t x : ℝ) := V (foot V t x)

/-- This is the speed of the reconstructed magnetic simple wave. -/
theorem Data.speed_eq (D : Data) (t x : ℝ) :
    speed (D.flow.R t x) (D.flow.S t x) = advect D.V t x := by
  rw [flow, right_eq, left_eq]
  rfl

/-- The speed solves the inviscid Burgers equation. -/
theorem Causal.burgers (h : Causal V) (hr : Regular V t δ) (x : ℝ) :
    let d := _root_.deriv V (foot V t x) / jac V t (foot V t x)
    Jet (advect V) t x (-advect V t x * d) d := by
  intro d u v s i j hu hv du dv
  subst t x
  have he := h.jet hr (v s) rfl rfl du dv
  convert (h.diff _).hasDerivAt.comp s he using 1
  · rfl
  unfold advect d
  ring

/-- Spatial slope as an exact rational function of the initial slope. -/
theorem Causal.first (h : Causal V) (hr : Regular V t δ) :
    _root_.deriv (advect V t) = fun x =>
      _root_.deriv V (foot V t x) / jac V t (foot V t x) := by
  funext x
  exact (Jet.space (h.burgers hr x)).deriv

/-- The second derivative carries three powers of the inverse Jacobian. -/
theorem Causal.second (h : Causal V) (hr : Regular V t δ) (hv : ContDiff ℝ 2 V) :
    _root_.deriv (_root_.deriv (advect V t)) = fun x =>
      _root_.deriv (_root_.deriv V) (foot V t x) / jac V t (foot V t x)^3 := by
  funext x
  rw [h.first hr]
  have hd : ContDiff ℝ 1 (_root_.deriv V) := hv.deriv'
  have hξ := Jet.space (h.jet hr x)
  have hv' := (hd.differentiable (by decide) _).hasDerivAt.comp x hξ
  have hJ := hr.1.trans_le (hr.2 (foot V t x))
  have d := hv'.fun_div ((hv'.const_mul t).const_add 1) hJ.ne'
  apply d.deriv.trans
  simp only [Function.comp_apply]
  unfold jac at hJ ⊢
  field_simp
  ring

private theorem cont_advect (h : Causal V) (hr : Regular V t δ) (hv : ContDiff ℝ 2 V) :
    Continuous (fun z => advect V t z ^ 2 + _root_.deriv (advect V t) z ^ 2 +
      _root_.deriv (_root_.deriv (advect V t)) z ^ 2) := by
  have hd : ContDiff ℝ 1 (_root_.deriv V) := hv.deriv'
  have hc : Continuous (foot V t) :=
    continuous_iff_continuousAt.mpr fun y => (Jet.space (h.jet hr y)).continuousAt
  have hj : Continuous (fun y => jac V t (foot V t y)) :=
    continuous_const.add (continuous_const.mul (hd.continuous.comp hc))
  have hn (y) := (hr.1.trans_le (hr.2 (foot V t y))).ne'
  rw [h.second hr hv, h.first hr]
  exact (((hv.continuous.comp hc).pow 2).add
    (((hd.continuous.comp hc).div hj hn).pow 2)).add
    ((((hd.continuous_deriv (by decide)).comp hc).div
      (hj.pow 3) (fun y => pow_ne_zero 3 (hn y))).pow 2)

/-- H² energy on the Eulerian interval bounded by the two fluid-wave
characteristics through a and b. -/
theorem Causal.h2_identity (h : Causal V) (hr : Regular V t δ)
    (hv : ContDiff ℝ 2 V) (a b : ℝ) :
    h2 (advect V t) (ray V t a) (ray V t b) =
      ∫ ξ in a..b, V ξ ^ 2 * jac V t ξ +
        _root_.deriv V ξ ^ 2 / jac V t ξ +
        _root_.deriv (_root_.deriv V) ξ ^ 2 / jac V t ξ ^ 5 := by
  have hj : Continuous (jac V t) :=
    continuous_const.add (continuous_const.mul (hv.continuous_deriv (by decide)))
  unfold h2
  rw [← intervalIntegral.integral_comp_mul_deriv (fun ξ _ => h.rate t ξ)
      hj.continuousOn (cont_advect h hr hv)]
  apply intervalIntegral.integral_congr
  intro ξ _
  have hp := hr.1.trans_le (hr.2 ξ)
  simp only [Function.comp_apply]
  rw [h.second hr hv, h.first hr]
  simp only [advect, h.back hr]
  field_simp

private theorem comparison (y p q J : ℝ) (hl : 1/2 ≤ J) (hh : J ≤ 2) :
    y^2 * J + p^2 / J + q^2 / J^5 ≤ 32 * (y^2 + p^2 + q^2) := by
  have hj : 0 < J := by linarith
  have h₁ : y^2 * J ≤ 32 * y^2 := by nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg y)]
  have h₂ : p^2 / J ≤ 32 * p^2 := by
    rw [div_le_iff₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg p)]
  have h₃ : q^2 / J^5 ≤ 32 * q^2 := by
    rw [div_le_iff₀ (pow_pos hj 5)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 5) (sq_nonneg q)]
  linarith

/-- A priori H² estimate for the characteristic coordinate up to half
the time supplied by the uniformly local H² bound. -/
theorem Causal.h2_bound (h : Causal V) (hv : ContDiff ℝ 2 V)
    (hb : LocalH2 V K) (hk : 0 ≤ K) (ht : |t| * K ≤ 1/2) (hab : a ≤ b) :
    h2 (advect V t) (ray V t a) (ray V t b) ≤ 32 * h2 V a b := by
  have hr := hb.regular hk hv (show t ∈ Data.strip K from ht.trans_lt (by norm_num))
  have hd : ContDiff ℝ 1 (_root_.deriv V) := hv.deriv'
  have hc := hd.continuous_deriv (by decide)
  have hj : Continuous (jac V t) := continuous_const.add (continuous_const.mul hd.continuous)
  have hne (y) := (hr.1.trans_le (hr.2 y)).ne'
  have hl : Continuous (fun ξ => V ξ ^ 2 * jac V t ξ +
        _root_.deriv V ξ ^ 2 / jac V t ξ +
        _root_.deriv (_root_.deriv V) ξ ^ 2 / jac V t ξ ^ 5) :=
    (((hv.continuous.pow 2).mul hj).add ((hd.continuous.pow 2).div hj hne)).add
      ((hc.pow 2).div (hj.pow 5) (fun y => pow_ne_zero 5 (hne y)))
  have hu : Continuous (fun ξ => 32 * (V ξ ^ 2 + _root_.deriv V ξ ^ 2 +
      _root_.deriv (_root_.deriv V) ξ ^ 2)) :=
    continuous_const.mul (((hv.continuous.pow 2).add (hd.continuous.pow 2)).add (hc.pow 2))
  rw [h.h2_identity hr hv, h2, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hl.intervalIntegrable _ _)
    (hu.intervalIntegrable _ _)
  intro ξ _
  have hq := mul_le_mul_of_nonneg_left (hb.gradient hk hv ξ) (abs_nonneg t)
  rw [← abs_mul] at hq
  apply comparison
  · exact le_trans (by linarith) (hr.2 ξ)
  · unfold jac
    linarith [(abs_le.mp hq).2]


end PhyslibElectromagnetism.Curved.Fast
