/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.LegendreSlopes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar orthogonality at every azimuthal order

Differentiate Legendre's equation k times before introducing the
weight. This keeps both endpoints regular. The Wronskian of any
two degrees vanishes at both poles, yielding orthogonality for the
physical area measure dx, where x = cos θ.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

open MeasureTheory

variable (l k : ℕ)

/-- Differentiating Legendre's equation k times gives the differential
equation for the polynomial after removal of the polar weight. -/
theorem D_equation (x : ℝ) :
    (1-x^2)*D l (k+2) x - 2*((k : ℝ)+1)*x*D l (k+1) x +
      (eigen l - eigen k)*D l k x = 0 := by
  have dx := hasDerivAt_id' x
  have dw := (dx.fun_pow 2).const_sub 1
  induction k generalizing x with
  | zero =>
    have hp := dw.fun_mul (D_deriv l 1 x)
    have h : HasDerivAt (fun y => (1-y^2)*D l 1 y) (-eigen l * D l 0 x) x :=
      (system l x).2.congr_of_eventuallyEq (Eventually.of_forall fun y => (system l y).1)
    have e := hp.unique h
    norm_num [eigen] at e ⊢
    linear_combination e
  | succ k ih =>
    have d := ((dw.fun_mul (D_deriv l (k+2) x)).fun_sub
      ((dx.const_mul (2*((k : ℝ)+1))).fun_mul (D_deriv l (k+1) x))).fun_add
        ((D_deriv l k x).const_mul (eigen l-eigen k))
    have e := d.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards with y
      exact ih y (hasDerivAt_id' y) (((hasDerivAt_id' y).fun_pow 2).const_sub 1)))
    norm_num [eigen] at e ⊢
    linear_combination e

/-- The weighted Sturm–Liouville identity holds even at ±1. -/
theorem weighted_derivative (x : ℝ) :
    HasDerivAt (fun y => (1-y^2)^(k+1)*D l (k+1) y)
      ((eigen k-eigen l)*(1-x^2)^k*D l k x) x := by
  apply (((((hasDerivAt_id' x).fun_pow 2).const_sub 1).fun_pow (k+1)).fun_mul
    (D_deriv l (k+1) x)).congr_deriv
  rw [Nat.succ_sub_one, pow_succ]
  norm_num
  linear_combination (1-x^2)^k * D_equation l k x

private def current (m : ℕ) (x : ℝ) :=
  (1-x^2)^(k+1)*D l (k+1) x*D m k x - (1-x^2)^(k+1)*D m (k+1) x*D l k x

private theorem d_current (m : ℕ) (x : ℝ) :
    HasDerivAt (current l k m)
      ((eigen m-eigen l)*((1-x^2)^k*D l k x*D m k x)) x := by
  apply (((weighted_derivative l k x).fun_mul (D_deriv m k x)).fun_sub
    ((weighted_derivative m k x).fun_mul (D_deriv l k x))).congr_deriv
  ring

/-- Orthogonality of the polynomial factors with their correct
order-dependent measure. -/
theorem D_orthogonal {l m : ℕ} (hlm : l ≠ m) :
    (∫ x in Icc (-1 : ℝ) 1, (1-x^2)^k*D l k x*D m k x) = 0 := by
  have hne : eigen m - eigen l ≠ 0 := by
    have h : (m : ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlm.symm)
    rw [show eigen m - eigen l = ((m : ℝ)-l)*(m+l+1) by unfold eigen; ring]
    exact mul_ne_zero h (by positivity)
  have hc : Continuous (fun x : ℝ => (eigen m-eigen l)*((1-x^2)^k*D l k x*D m k x)) :=
    continuous_const.mul ((((continuous_const.sub (continuous_id.pow 2)).pow k).mul
      (D_smooth l k 0).continuous).mul (D_smooth m k 0).continuous)
  apply mul_left_cancel₀ hne
  rw [mul_zero, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => d_current l k m y) (hc.intervalIntegrable _ _)]
  simp [current]

/-- Continuous representative of the associated Legendre function
on the closed polar interval. -/
def polarMode (l k : ℕ) (x : ℝ) : ℝ := (-Real.sqrt (1-x^2))^k * D l k x

/-- Smoothness in the polar angle is consistent with a continuous
function of cos θ at both poles. -/
theorem polarMode_continuous : Continuous (polarMode l k) :=
  (((continuous_const.sub (continuous_id.pow 2)).sqrt.neg).pow k).mul
    (D_smooth l k 0).continuous

/-- Identification with the Maxwell modes on the original chart. -/
theorem polarMode_cos {θ : ℝ} (hs : 0 < sin θ) : polarMode l k (cos θ) = P l k θ := by
  rw [polarMode, P_eq_D l k hs.ne', ← sin_sq, sqrt_sq hs.le]

/-- Orthogonality for the physical measure, with no extra weight. -/
theorem polarMode_orthogonal {l m : ℕ} (hlm : l ≠ m) :
    (∫ x in Icc (-1 : ℝ) 1, polarMode l k x * polarMode m k x) = 0 := by
  rw [← D_orthogonal k hlm]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have h : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  simp only [polarMode]
  rw [mul_mul_mul_comm, ← mul_pow, ← sq, neg_sq, Real.sq_sqrt h]
  ring

end PhyslibElectromagnetism.Curved.Angular
