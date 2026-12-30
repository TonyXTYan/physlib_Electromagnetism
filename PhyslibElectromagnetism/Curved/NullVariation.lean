/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullRiemann
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Varying the observation point and the retarded endpoint

For a moving source the last contributing event changes with the
observer. We separate its derivative from the integral of the interior
field. A shrinking interval is rescaled to [0,1], so its contribution
only uses continuity of the kernel at the endpoint.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open Filter Set MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {C x b y : ℝ}

private theorem average {F : ℝ × ℝ → ℝ} (hf : Continuous F) (b : ℝ) :
    Continuous (fun z : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (z.1, b + (z.2 - b)*t)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : ℝ × ℝ) t => F (z.1, b + (z.2-b)*t))
  exact hf.comp (continuous_fst.fst.prodMk
    (continuous_const.add ((continuous_fst.snd.sub continuous_const).mul continuous_snd)))

/-- A moving endpoint contributes its speed times the integrand.
No derivative of the integrand is needed for this boundary term. -/
theorem endpoint {F : ℝ × ℝ → ℝ} {p q : ℝ → ℝ} (hf : Continuous F)
    (hp : ContinuousAt p x) (hq : HasDerivAt q y x) (he : q x = b) :
    HasDerivAt (fun z => ∫ s in b..q z, F (p z,s)) (y * F (p x,b)) x := by
  let J (z : ℝ) := ∫ t in (0 : ℝ)..1, F (p z, b + (q z-b)*t)
  have hc : ContinuousAt J x := (average hf b).continuousAt.comp (hp.prodMk hq.continuousAt)
  have hj : J x = F (p x,b) := by simp [J, he]
  have heq (z : ℝ) : (∫ s in b..q z, F (p z,s)) = (q z-b) * J z := by
    simpa [J, smul_eq_mul] using (intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun s => F (p z,s)) (q z-b) b).symm
  rw [hasDerivAt_iff_tendsto_slope, ← hj]
  refine (hq.tendsto_slope.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards with z
  simp only [slope_def_field, heq, he, sub_self, zero_mul, sub_zero]
  ring

/-- The Riemann function along any differentiable observation path
at fixed source a. The derivatives are given by null-edge integrals. -/
theorem along (hv : Continuous V) (h : Bounded V C) (a : ℝ)
    {p q : ℝ → ℝ} {d e : ℝ} (hp : HasDerivAt p d x) (hq : HasDerivAt q e x) :
    HasDerivAt (fun z => riemann V (a,p z,q z))
      (d * du V (a,p x,q x) + e * dv V (a,p x,q x)) x := by
  have hd : Continuous (fun z : ℝ × ℝ => du V (a,z.2,z.1)) :=
    (first_continuous hv h).1.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  have ha := endpoint hd hq.continuousAt hp rfl
  have hb := (first hv h a (p x) (q x)).2.scomp x hq
  apply (ha.add hb).congr_of_eventuallyEq
  filter_upwards with z
  have hc : Continuous (fun s => du V (a,s,q z)) :=
    (first_continuous hv h).1.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  change riemann V (a,p z,q z) =
    (∫ s in p x..p z, du V (a,s,q z)) + riemann V (a,p x,q z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (first hv h a s (q z)).1)
    (hc.intervalIntegrable _ _), sub_add_cancel]

private theorem fixed {F G : ℝ × ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (he : ∀ r s, HasDerivAt (fun z => F (z,s)) (G (r,s)) r) (a b x : ℝ) :
    HasDerivAt (fun r => ∫ s in a..b, F (r,s)) (∫ s in a..b, G (x,s)) x := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (x-1) (x+1) ×ˢ uIcc a b))
  have hn : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc (r : ℝ) : Continuous (fun s => F (r,s)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun s => G (x,s)) := hg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r s => F (r,s)) (F' := fun r s => G (r,s)) (bound := fun _ => B) hn
    (Eventually.of_forall fun r => (hc r).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) hd.aestronglyMeasurable
    (Eventually.of_forall fun s hs r hr => hB (r,s) ⟨hr,uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ r _ => he r s)).2

/-- Leibniz rule on a finite source interval, retaining its endpoint
contribution even when the incoming and outgoing null cuts differ. -/
theorem leibniz {F G : ℝ × ℝ → ℝ} {q : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ r s, HasDerivAt (fun z => F (z,s)) (G (r,s)) r)
    (a : ℝ) (hq : HasDerivAt q y x) (he : q x = b) :
    HasDerivAt (fun z => ∫ s in a..q z, F (z,s))
      ((∫ s in a..b, G (x,s)) + y * F (x,b)) x := by
  apply ((fixed hf hg hd a b x).add (endpoint hf continuousAt_id hq he)).congr_of_eventuallyEq
  filter_upwards with z
  have hc : Continuous (fun s => F (z,s)) := hf.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b (q z))).symm

end PhyslibElectromagnetism.Curved.NullGreen
