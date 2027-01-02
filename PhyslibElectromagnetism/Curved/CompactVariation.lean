/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Action
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating an action on a compact test region

Continuity in the chart point and C¹ dependence on the variation
parameter suffice. Requiring differentiability in the chart point of
the Ricci tensor would impose an extra metric derivative. We use a
compact tube to obtain a common parameter neighbourhood for all events.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open MeasureTheory
open scoped Topology

/-- Continuous density with a jointly continuous parameter derivative.
The set W is a region of parameter-event pairs. -/
structure Parametric (W : Set (ℝ × SpaceTime 3)) (f : ℝ → SpaceTime 3 → ℝ) : Prop where
  value : ContinuousOn f.uncurry W
  diff : ∀ z ∈ W, DifferentiableAt ℝ (fun s => f s z.2) z.1
  slope : ContinuousOn (fun z => deriv (fun s => f s z.2) z.1) W

namespace Parametric
variable {W : Set (ℝ × SpaceTime 3)} {f g : ℝ → SpaceTime 3 → ℝ}

/-- A continuous field independent of the variation parameter has zero parameter derivative. -/
theorem fixed {a : SpaceTime 3 → ℝ}
    (ha : ContinuousOn (fun z : ℝ × SpaceTime 3 => a z.2) W) :
    Parametric W (fun _ => a) :=
  ⟨ha, fun _ _ => differentiableAt_const _, by simp [continuousOn_const]⟩

/-- A constant density satisfies the parameter regularity conditions on any region. -/
theorem const (a : ℝ) : Parametric W (fun _ _ => a) :=
  fixed continuousOn_const

/-- The variation parameter itself is jointly continuous and has derivative one. -/
theorem parameter : Parametric W (fun s _ => s) :=
  ⟨continuous_fst.continuousOn, fun _ _ => differentiableAt_id, by simp [continuousOn_const]⟩

/-- Parameter regularity is preserved by adding two densities. -/
theorem add (hf : Parametric W f) (hg : Parametric W g) :
    Parametric W (fun s x => f s x + g s x) := by
  refine ⟨hf.value.add hg.value, fun z hz => (hf.diff z hz).add (hg.diff z hz), ?_⟩
  exact (hf.slope.add hg.slope).congr (fun z hz => deriv_fun_add (hf.diff z hz) (hg.diff z hz))

/-- Parameter regularity is preserved by subtracting two densities. -/
theorem sub (hf : Parametric W f) (hg : Parametric W g) :
    Parametric W (fun s x => f s x - g s x) := by
  refine ⟨hf.value.sub hg.value, fun z hz => (hf.diff z hz).sub (hg.diff z hz), ?_⟩
  exact (hf.slope.sub hg.slope).congr (fun z hz => deriv_fun_sub (hf.diff z hz) (hg.diff z hz))

/-- The product rule preserves joint continuity of the parameter derivative. -/
theorem mul (hf : Parametric W f) (hg : Parametric W g) :
    Parametric W (fun s x => f s x * g s x) := by
  refine ⟨hf.value.mul hg.value, fun z hz => (hf.diff z hz).mul (hg.diff z hz), ?_⟩
  exact ((hf.slope.mul hg.value).add (hf.value.mul hg.slope)).congr
    (fun z hz => deriv_fun_mul (hf.diff z hz) (hg.diff z hz))

/-- The reciprocal has a continuous parameter derivative on a region without zeros. -/
theorem inv (hf : Parametric W f) (hn : ∀ z ∈ W, f z.1 z.2 ≠ 0) :
    Parametric W (fun s x => (f s x)⁻¹) := by
  refine ⟨hf.value.inv₀ (fun z hz => hn z hz), fun z hz => (hf.diff z hz).inv (hn z hz), ?_⟩
  exact (hf.slope.neg.div (hf.value.pow 2) (fun z hz => pow_ne_zero 2 (hn z hz))).congr
    (fun z hz => ((hf.diff z hz).hasDerivAt.inv (hn z hz)).deriv)

/-- Taking the square root preserves parameter regularity on a strictly positive region. -/
theorem sqrt (hf : Parametric W f) (hn : ∀ z ∈ W, 0 < f z.1 z.2) :
    Parametric W (fun s x => Real.sqrt (f s x)) := by
  refine ⟨hf.value.sqrt, fun z hz => (hf.diff z hz).sqrt (hn z hz).ne', ?_⟩
  exact (hf.slope.div (continuousOn_const.mul hf.value.sqrt)
    (fun z hz => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr (hn z hz)).ne')).congr
    (fun z hz => ((hf.diff z hz).hasDerivAt.sqrt (hn z hz).ne').deriv)

/-- Scaling a density by a constant divisor preserves parameter regularity. -/
theorem div_const (hf : Parametric W f) (c : ℝ) :
    Parametric W (fun s x => f s x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

/-- Finite sums of densities preserve parameter regularity, as needed for contractions. -/
theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℝ → SpaceTime 3 → ℝ}
    (h : ∀ i, Parametric W (a i)) :
    Parametric W (fun t x => ∑ i ∈ s, a i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (W := W) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Finite products preserve parameter regularity, as needed for the determinant. -/
theorem prod {ι : Type*} (s : Finset ι) {a : ι → ℝ → SpaceTime 3 → ℝ}
    (h : ∀ i, Parametric W (a i)) :
    Parametric W (fun t x => ∏ i ∈ s, a i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (W := W) 1)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

/-- The parameter derivative commutes with integration over K. The
neighbourhood in the parameter is obtained from compactness, so the
pointwise derivative formula is sufficient at zero. -/
theorem integral {K : Set (SpaceTime 3)} {d : SpaceTime 3 → ℝ}
    (hf : Parametric W f) (hw : IsOpen W) (hc : IsCompact K)
    (hk : ∀ x ∈ K, ((0 : ℝ), x) ∈ W) (hd : ∀ x ∈ K, HasDerivAt (fun s => f s x) (d x) 0) :
    HasDerivAt (fun s => ∫ x in K, f s x) (∫ x in K, d x) 0 := by
  obtain ⟨u,v,hu,_,hz,hv,hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hc hw
    (fun z h => by rcases z with ⟨s,x⟩; obtain ⟨rfl,hx⟩ := h; exact hk x hx)
  have hsub : u ×ˢ K ⊆ W := Set.Subset.trans (Set.prod_mono_right hv) hs
  have h0 : (0 : ℝ) ∈ u := hz rfl
  have hslope : ContinuousOn (fun z : ℝ × SpaceTime 3 =>
      fderiv ℝ (fun s => f s z.2) z.1) (u ×ˢ K) := by
    simp_rw [← toSpanSingleton_deriv]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn
      (hf.slope.mono hsub)
  have he := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (𝕜 := ℝ) (F := f) (hu.mem_nhds h0) hc hc.measurableSet
    hc.measure_lt_top.ne (Set.Subset.refl K) (hf.value.mono hsub)
    (fun x hx s hs => (hf.diff (s,x) (hsub ⟨hs,hx⟩)).differentiableWithinAt) hslope
  apply he.hasDerivAt.congr_deriv
  have hg : ContinuousOn (fun x => fderiv ℝ (fun s => f s x) 0) K :=
    ContinuousOn.uncurry_left (f := fun s x => fderiv ℝ (fun a => f a x) s) 0 h0 hslope
  have hi : Integrable (fun x => fderiv ℝ (fun s => f s x) 0) (volume.restrict K) :=
    hg.integrableOn_compact hc
  rw [ContinuousLinearMap.integral_apply hi]
  exact setIntegral_congr_fun hc.measurableSet (fun x hx => (hd x hx).deriv)

end Parametric
end PhyslibElectromagnetism.Curved.Gravity
