/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalField
public import PhyslibElectromagnetism.Curved.Superposition
import Mathlib.Tactic.FinCases

/-!
# Maxwell separation at every azimuthal order

Differentiate the five independent entries of the metric-weighted
field on a static spherical background. The charge and radial equations
cancel by the angular curl construction. The two remaining equations
are multiples of the same radial Regge–Wheeler operator as at k = 0.
Work in the chart sin θ > 0 with G = c = 1.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Angular Scattering

variable {x : SpaceTime 3} {S : StaticSphericalMetric}
variable (l k : ℕ) (δ : ℝ) (m : Mode)

/-- Direction of the angular divergence, with its first index raised
and multiplied by sin θ. -/
def angular (x : SpaceTime 3) (j : Idx) : ℝ :=
  if j = θ₂ then P l k (polar x) * Angular.slope k δ (x φ₃)
  else if j = φ₃ then -(Q l k (polar x) / Real.sin (polar x)) * phase k δ (x φ₃)
  else 0

private theorem component (hR : ContDiffAt ℝ 2 m.R (radius x)) (hx : x ∈ regular S)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (ω : ℝ)
    (ht : deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀)) (j : Idx) :
    divergence (density l k δ m S) x j = m.T (x t₀) * angular l k δ x j /
      S.metricFn (radius x) * Multipole.radial l m S ω (radius x) := by
  have hs := hx.2.2
  have hr := hx.1
  have hn := hx.2.1
  have dt := (m.time.differentiable (by decide) (x t₀)).hasDerivAt
  have ddt := (m.time.differentiable_deriv_two (x t₀)).hasDerivAt
  have dr := hR.differentiableAt (by decide)
  have da : DifferentiableAt ℝ (fun r => m.R r / S.metricFn r) (radius x) :=
    dr.div hf hn
  have db : DifferentiableAt ℝ (m.momentum S) (radius x) :=
    hf.mul ((hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide))
  have dc : DifferentiableAt ℝ (fun r => m.R r / r^2) (radius x) :=
    dr.div ((hasDerivAt_id' _).differentiableAt.pow 2) (pow_ne_zero _ hr)
  have p := (assoc_system l k hs).1
  have q := (assoc_system l k hs).2.fun_div (Real.hasDerivAt_sin _) hs
  have f := phase_system k δ (x φ₃)
  have d₁ := partial_eq ddt da.hasDerivAt p f.2
  have d₂ := partial_eq ddt da.hasDerivAt q f.1
  have d₃ := partial_eq dt db.hasDerivAt p f.2
  have d₄ := partial_eq dt db.hasDerivAt q f.1
  have d₅ := partial_eq dt dc.hasDerivAt (p.const_mul (eigen l)) f.1
  have four (u : Idx → ℝ) : ∑ i, u i = u t₀ + (u r₁ + (u θ₂ + u φ₃)) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  rw [divergence, four]
  fin_cases j <;>
    simp [density, skew, angular, deriv_const_at, deriv_neg_at, d₁, d₂, d₃, d₄, d₅, ht,
      Multipole.radial] <;> field_simp <;> ring

/-- All four divergences from dA for arbitrary real phase and order.
No nonzero-mode or non-node assumption is needed in this direction. -/
theorem residual (hR : ContDiffAt ℝ 2 m.R (radius x)) (hx : x ∈ regular S)
    (hs : 0 < Real.sin (polar x)) (hf : DifferentiableAt ℝ S.metricFn (radius x)) (ω : ℝ)
    (ht : deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀)) (j : Idx) :
    divergence (flux Radial.weight (ginvComp S) (field (potential l k δ m))) x j =
      m.T (x t₀) * angular l k δ x j / S.metricFn (radius x) *
        Multipole.radial l m S ω (radius x) := by
  rw [← component l k δ m hR hx hf ω ht j]
  have nr := eventually_regular S hx hf.continuousAt
  have hp : ∀ᶠ y in 𝓝 x, 0 < Real.sin (polar y) :=
    (Real.continuous_sin.continuousAt.comp
      (differentiableAt_coord θ₂ x).continuousAt).eventually (lt_mem_nhds hs)
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 m.R (radius y) :=
    (differentiableAt_coord r₁ x).continuousAt.eventually (hR.eventually (by simp))
  exact Finset.sum_congr rfl fun i _ => deriv_congr_nhds i
    (((nr.and hp).and hd).mono fun _ h => congrFun (congrFun
      (flux_eq l k δ m (h.2.differentiableAt (by decide)) h.1.1 h.1.2) i) j)

/-- Any separated radial solution produces vacuum fields in both
parity sectors, with the same frequency, radial mode and azimuthal order. -/
theorem vacuum (hR : ContDiffAt ℝ 2 m.R (radius x)) (hx : x ∈ regular S)
    (hs : 0 < Real.sin (polar x)) (hf : DifferentiableAt ℝ S.metricFn (radius x)) (ω : ℝ)
    (ht : deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀))
    (h : Multipole.radial l m S ω (radius x) = 0) :
    Vacuum S (field (potential l k δ m)) x ∧
      Vacuum S (star S (field (potential l k δ m))) x := by
  have v : Vacuum S (field (potential l k δ m)) x := by
    refine of_potential hx hf (smooth l k δ m hR hs.ne') fun j => ?_
    rw [residual l k δ m hR hx hs hf ω ht j, h, mul_zero]
  exact ⟨v, v.star hx hf.continuousAt⟩

end PhyslibElectromagnetism.Curved.SphericalWave
