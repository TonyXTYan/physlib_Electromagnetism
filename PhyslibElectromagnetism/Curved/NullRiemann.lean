/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# The radial Riemann function solves the characteristic problem

The uniform summability estimates justify both exchanges of integral
and series. Differentiating the resulting Volterra equation twice by
the fundamental theorem of calculus recovers the wave equation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open Filter Set MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {C : ℝ}

private theorem commute {f : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, Continuous (f n)) (hB : Summable B)
    (h : ∀ n x, x ∈ uIcc 0 b → ‖f n x‖ ≤ B n) :
    (∑' n, ∫ t in (0 : ℝ)..b, f n t) = ∫ t in (0 : ℝ)..b, ∑' n, f n t := by
  have ht := (tendstoUniformlyOn_tsum hB h).tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (Eventually.of_forall fun s =>
      continuousOn_finsetSum s (fun n _ => (hf n).continuousOn))
  apply HasSum.tsum_eq
  unfold HasSum
  exact ht.congr' (Eventually.of_forall fun s => intervalIntegral.integral_finsetSum
    (fun i _ => (hf i).intervalIntegrable _ _))

private theorem inner (hv : Continuous V) (h : Bounded V C) (a u v : ℝ) :
    (∑' n, ∫ t in (0 : ℝ)..v, coefficient V (a,u,t) * term V n (a,u,t)) =
      ∫ t in (0 : ℝ)..v, coefficient V (a,u,t) * riemann V (a,u,t) := by
  have hc (n : ℕ) : Continuous (fun t => coefficient V (a,u,t) * term V n (a,u,t)) :=
    ((coefficient_continuous hv).mul (term_continuous hv n)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  simp only [riemann, ← tsum_mul_left]
  apply commute hc ((Real.summable_pow_div_factorial (C * |v| * |u|)).mul_left C)
  intro n t ht
  rw [norm_mul]
  exact mul_le_mul (coefficient_bound h _) (uniform_estimate h n le_rfl (abs_segment ht))
    (norm_nonneg _) h.1

/-- The sum of the convergent series satisfies the two-dimensional
Volterra equation with characteristic datum 1. -/
theorem volterra (hv : Continuous V) (h : Bounded V C) (a u v : ℝ) :
    riemann V (a,u,v) = 1 + ∫ s in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v,
      coefficient V (a,s,t) * riemann V (a,s,t) := by
  unfold riemann
  rw [(summable h (a,u,v)).tsum_eq_zero_add]
  refine congrArg (1 + ·) ?_
  let f (n : ℕ) (s : ℝ) := ∫ t in (0 : ℝ)..v, coefficient V (a,s,t) * term V n (a,s,t)
  have hf (n : ℕ) : Continuous (f n) :=
    (primitive_continuous ((coefficient_continuous hv).mul (term_continuous hv n))).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have he : ∀ n s, s ∈ uIcc 0 u →
      ‖f n s‖ ≤ C * ((C * |v| * |u|)^n / n.factorial) * |v| := by
    intro n s hs
    have ht (t : ℝ) (ht : t ∈ uIoc 0 v) :
        ‖coefficient V (a,s,t) * term V n (a,s,t)‖ ≤ C * ((C * |v| * |u|)^n / n.factorial) := by
      rw [norm_mul]
      exact mul_le_mul (coefficient_bound h _)
        (uniform_estimate h n (abs_segment hs) (abs_segment (uIoc_subset_uIcc ht)))
        (norm_nonneg _) h.1
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const ht
  have hc := commute hf (((Real.summable_pow_div_factorial (C * |v| * |u|)).mul_left C).mul_right |v|) he
  apply hc.trans
  exact intervalIntegral.integral_congr (fun s _ => inner hv h a s v)

/-- Both null edges carry the free value, for all source points. -/
theorem edges (hv : Continuous V) (h : Bounded V C) (a t : ℝ) :
    riemann V (a,0,t) = 1 ∧ riemann V (a,t,0) = 1 := by
  rw [volterra hv h, volterra hv h a t 0]
  simp

/-- The smooth interior interaction density. -/
def density (V : ℝ → ℝ) (x : Point) := coefficient V x * riemann V x

/-- Joint continuity of the mixed derivative. -/
theorem density_continuous (hv : Continuous V) (h : Bounded V C) : Continuous (density V) :=
  (coefficient_continuous hv).mul (riemann_continuous hv h)

/-- First null derivative. -/
def du (V : ℝ → ℝ) (x : Point) :=
  ∫ t in (0 : ℝ)..x.2.2, density V (x.1,x.2.1,t)

/-- Second null derivative, in the other characteristic direction. -/
def dv (V : ℝ → ℝ) (x : Point) :=
  ∫ s in (0 : ℝ)..x.2.1, density V (x.1,s,x.2.2)

/-- Both first derivatives are continuous, including on the two null edges. -/
theorem first_continuous (hv : Continuous V) (h : Bounded V C) :
    Continuous (du V) ∧ Continuous (dv V) := by
  refine ⟨primitive_continuous (density_continuous hv h), ?_⟩
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x : Point => fun s => density V (x.1,s,x.2.2)) _ continuous_snd.fst
  exact (density_continuous hv h).comp
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd))

/-- Fubini on a compact oriented rectangle. -/
theorem exchange {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) (u v : ℝ) :
    (∫ s in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v, f s t) =
      ∫ t in (0 : ℝ)..v, ∫ s in (0 : ℝ)..u, f s t :=
  intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- An oriented primitive of a continuous function differentiates at
all real endpoints. -/
theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, f s) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Both first derivatives of the Riemann function. -/
theorem first (hv : Continuous V) (h : Bounded V C) (a u v : ℝ) :
    HasDerivAt (fun s => riemann V (a,s,v)) (du V (a,u,v)) u ∧
    HasDerivAt (fun t => riemann V (a,u,t)) (dv V (a,u,v)) v := by
  obtain ⟨hu, hw⟩ := first_continuous hv h
  constructor
  · have hc : Continuous (fun s => du V (a,s,v)) :=
      hu.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ((primitive_deriv hc u).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun s => volterra hv h a s v)
  · have hc : Continuous (fun t => dv V (a,u,t)) :=
      hw.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    apply ((primitive_deriv hc v).const_add 1).congr_of_eventuallyEq
    filter_upwards with t
    rw [volterra hv h]
    exact congrArg (1 + ·) (exchange (f := fun s y => density V (a,s,y))
      ((density_continuous hv h).comp (continuous_const.prodMk continuous_id)) u t)

/-- The classical mixed wave equation in both derivative orders. -/
theorem mixed (hv : Continuous V) (h : Bounded V C) (a u v : ℝ) :
    HasDerivAt (fun t => du V (a,u,t)) (density V (a,u,v)) v ∧
    HasDerivAt (fun s => dv V (a,s,v)) (density V (a,u,v)) u := by
  have hc := density_continuous hv h
  exact ⟨primitive_deriv (f := fun t => density V (a,u,t))
    (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) v,
    primitive_deriv (f := fun s => density V (a,s,v))
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) u⟩

end PhyslibElectromagnetism.Curved.NullGreen
