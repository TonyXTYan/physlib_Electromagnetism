/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Steady filament currents in vacuum

Take the Biot–Savart and Neumann integrands as inputs in right-handed
Cartesian SI coordinates. Lengths are in metres, current in amperes,
μ in H/m, magnetic field in tesla and mutual inductance in henries.

For a straight segment the longitudinal coordinate u increases along the
current, with u = 0 at the perpendicular foot on its supporting line.
The observation point lies at perpendicular distance h > 0. Take the
positive field direction along the unit tangent crossed with the unit
perpendicular towards the observer. The calculation is for one contribution
to the field of a closed circuit. The wires have no cross-sectional area.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Magnetostatics

open MeasureTheory Set Real

/-- Endpoint factor for an observer at perpendicular distance h > 0. -/
def endpoint (h u : ℝ) : ℝ := u / (h * √(h^2+u^2))

/-- The Biot–Savart integrand without μI/(4π) is the derivative of the
endpoint factor whenever the observer is off the supporting line. -/
theorem endpoint_deriv (h u : ℝ) (hh : 0 < h) :
    HasDerivAt (endpoint h) (h / (√(h^2+u^2))^3) u := by
  have hp : 0 < h^2 + u^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _)
  have hs := Real.sqrt_pos_of_pos hp
  have hd := (((hasDerivAt_id' u).pow 2).const_add (h^2)).sqrt hp.ne'
  refine ((hasDerivAt_id' u).div (hd.const_mul h) (mul_pos hh hs).ne').congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- Exact signed field of a finite straight segment, with oriented
endpoints a and b and nonzero perpendicular distance h. -/
theorem segment_field (μ I a b h : ℝ) (hh : 0 < h) :
    (∫ u in a..b, μ * I / (4 * π) * (h / (√(h^2+u^2))^3)) =
      μ * I / (4 * π) * (endpoint h b - endpoint h a) := by
  rw [intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => endpoint_deriv h x hh)
  apply Continuous.intervalIntegrable
  apply continuous_const.div
  · fun_prop
  · intro x
    exact pow_ne_zero _ (Real.sqrt_pos_of_pos
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))).ne'

local notation "Vec" => EuclideanSpace ℝ (Fin 3)

/-- Neumann contribution of two oriented C¹ arcs on [0,1]. For a closed
piecewise smooth loop sum over the disjoint pairs of arcs across the loops. -/
def neumann (μ : ℝ) (p q : ℝ → Vec) : ℝ :=
  μ / (4 * π) * ∫ u in Icc (0 : ℝ) 1, ∫ v in Icc (0 : ℝ) 1,
    inner ℝ (deriv p u) (deriv q v) / ‖p u - q v‖

/-- Reciprocity for disjoint C¹ arcs. Continuity on the compact parameter
square gives the integrability needed to interchange the two integrals.
Closedness is unnecessary for the individual contributions. -/
theorem neumann_reciprocity (μ : ℝ) (p q : ℝ → Vec)
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (apart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, p u ≠ q v) :
    neumann μ p q = neumann μ q p := by
  let K := Icc (0 : ℝ) 1
  let f := fun u v => inner ℝ (deriv p u) (deriv q v) / ‖p u - q v‖
  have hf : ContinuousOn (Function.uncurry f) (K ×ˢ K) := by
    have dp := hp.continuous_deriv_one
    have dq := hq.continuous_deriv_one
    have cp := hp.continuous
    have cq := hq.continuous
    unfold Function.uncurry f
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (apart _ hx.1 _ hx.2))
  have hi : Integrable (Function.uncurry f) ((volume.restrict K).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold neumann
  rw [integral_integral_swap hi]
  simp only [K, f, norm_sub_rev (p _) (q _), real_inner_comm (deriv p _) (deriv q _)]

end PhyslibElectromagnetism.Magnetostatics

end
