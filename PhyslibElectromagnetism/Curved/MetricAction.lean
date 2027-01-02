/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MetricFamily
public import PhyslibElectromagnetism.Curved.MetricWork
public import PhyslibElectromagnetism.Curved.ActionRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Metric formulation of the coupled variation

For a path of coordinate metrics use its own curvature at every parameter.
The local formula is valid for arbitrary symmetric inverse-metric velocities.
On a compact region the surface integral vanishes when the induced connection
perturbation is C¹ with support inside the region. To differentiate under
the integral we require continuous density and continuous dependence of
its first parameter derivative on parameter and position.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity

open GeneralRelativity MeasureTheory
open scoped SpaceTime Topology

variable {C : ℝ → CoordinateMetric 3} {x : SpaceTime 3}

/-- Full first variation along a smooth family of metrics with the two-form
held fixed. The inverse-metric velocity can be any symmetric tensor.
The divergence contains the induced change of the Levi-Civita connection. -/
theorem metric_coupled (h : Regular (C 0) x) (hc : SmoothConnection C x)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), x ∈ (C t).domain)
    (Λ : ℝ) (F : SpaceTime 3 → Tensor) (hf : ∀ i j, F x i j = -F x j i)
    {D : Tensor} (hd : HasDerivAt (fun t => (C t).ginvComp x) D 0) :
    HasDerivAt (fun t => coupled Λ ((C t).ginvComp x) ((C t).ricciComp x) (F x))
      ((weight (C 0) x * pair D (residual (C 0) Λ F x) + surface (C 0) (induced C) x) /
        (16 * Real.pi)) 0 := by
  have hd' (i j : Idx) : HasDerivAt (fun t => (C t).ginvComp x i j) (D i j) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have sym (i j : Idx) : D i j = D j i := by
    exact (hd' i j).unique ((hd' j i).congr_of_eventuallyEq
      (hm.mono fun t ht => (C t).ginvComp_symm ht i j))
  have ha := (action_diff h.negative (F x)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : pair D (residual (C 0) Λ F x) = pair D (geometry (C 0) Λ x) -
      8 * Real.pi * pair D (stress ((C 0).gComp x) ((C 0).ginvComp x) (F x)) := by
    simp only [residual, pair, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm (D _ _) (8 * Real.pi)]
  apply (((metric_variation h hc Λ hd).div_const (16 * Real.pi)).fun_add ha).congr_deriv
  rw [hilbert_direction h.negative hf D sym, h.inverse, he]
  unfold weight pair
  field_simp
  ring

/-- Integrating along actual metrics, the first variation vanishes at
a solution for perturbations with compactly supported induced connection.
The open set W contains the tested region at parameter zero. -/
theorem metric_stationary {F : SpaceTime 3 → Tensor} {Λ : ℝ}
    {U K : Set (SpaceTime 3)} {W : Set (ℝ × SpaceTime 3)}
    (h : Patch (C 0) F U) (hc : IsCompact K) (hu : K ⊆ U)
    (hw : IsOpen W) (hk : ∀ x ∈ K, ((0 : ℝ), x) ∈ W)
    (hm : ∀ x ∈ K, ∀ᶠ t in 𝓝 (0:ℝ), x ∈ (C t).domain)
    (hg : ∀ x ∈ K, SmoothConnection C x)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ (fun t => (C t).ginvComp x) 0)
    (hl : ∀ a i j, ContDiff ℝ 1 (fun y => induced C y a i j))
    (hs : ∀ a i j, tsupport (fun y => induced C y a i j) ⊆ K)
    (hp : Parametric W (fun t z =>
      coupled Λ ((C t).ginvComp z) ((C t).ricciComp z) (F z)))
    (he : ∀ x ∈ K, ∀ i j, residual (C 0) Λ F x i j = 0) :
    HasDerivAt (fun t => ∫ z in K,
      coupled Λ ((C t).ginvComp z) ((C t).ricciComp z) (F z)) 0 0 := by
  have ht : Test U K (fun _ => 0) (induced C) :=
    ⟨hc, hu, contDiff_const, by simp, hl, hs⟩
  have hv (z : SpaceTime 3) (hz : z ∈ K) :
      HasDerivAt (fun t => coupled Λ ((C t).ginvComp z) ((C t).ricciComp z) (F z))
        (surface (C 0) (induced C) z / (16 * Real.pi)) 0 := by
    simpa only [pair, he z hz, mul_zero, Finset.sum_const_zero, zero_add] using
      metric_coupled (h.regular z (hu hz)) (hg z hz) (hm z hz) Λ F
        (h.skew z (hu hz)) (hd z hz).hasDerivAt
  apply (hp.integral hw hc hk hv).congr_deriv
  rw [integral_div, surface_integral h ht, zero_div]

end PhyslibElectromagnetism.Curved.Gravity
