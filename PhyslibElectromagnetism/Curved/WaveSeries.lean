/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Superposition
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FinCases

/-!
# Normal convergence of Maxwell field expansions

Use the field strengths directly. On an open connected patch assume
component convergence at one event and a summable uniform majorant for
the first derivatives. The field series is then differentiable, with
both vacuum laws. The metric may vary across the patch. No separate
bound for derivatives of the density is needed.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Set

variable {ι : Type*} {s : Set (SpaceTime 3)} {x : SpaceTime 3}
  {F : ι → SpaceTime 3 → Tensor} {S : StaticSphericalMetric}

/-- Sum the two-form components over the discrete mode labels. -/
def series (F : ι → SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j : Idx) :=
  ∑' n, F n x i j

/-- A summable bound on the first derivatives of one component. -/
def Dominated (s : Set (SpaceTime 3)) (f : ι → SpaceTime 3 → ℝ) : Prop :=
  ∃ u : ι → ℝ, Summable u ∧ ∀ n, ∀ y ∈ s, ‖fderiv ℝ (f n) y‖ ≤ u n

/-- Assumptions for normal reconstruction. Only one point of absolute
convergence of each component is needed on a preconnected patch. -/
structure Normal (s : Set (SpaceTime 3)) (F : ι → SpaceTime 3 → Tensor) : Prop where
  point : ∃ x ∈ s, ∀ i j, Summable (fun n => F n x i j)
  bound : ∀ i j, Dominated s (fun n y => F n y i j)

private theorem diff_series {f : ι → SpaceTime 3 → ℝ}
    (ho : IsOpen s) (hc : IsPreconnected s) (hd : ∀ n, ∀ y ∈ s, DifferentiableAt ℝ (f n) y)
    {x₀ : SpaceTime 3} (h₀ : x₀ ∈ s) (hs : Summable fun n => f n x₀)
    (hb : Dominated s f) (hx : x ∈ s) :
    Summable (fun n => f n x) ∧ DifferentiableAt ℝ (fun y => ∑' n, f n y) x ∧
    ∀ i : Idx, HasSum (fun n => ∂_ i (f n) x) (∂_ i (fun y => ∑' n, f n y) x) := by
  obtain ⟨u, hu, hb⟩ := hb
  have d (n : ι) (y : SpaceTime 3) (hy : y ∈ s) := (hd n y hy).hasFDerivAt
  have h := hasFDerivAt_tsum_of_isPreconnected hu ho hc d hb h₀ hs hx
  refine ⟨summable_of_summable_hasFDerivAt_of_isPreconnected hu ho hc d hb h₀ hs hx,
    h.differentiableAt, fun i => ?_⟩
  have hf : Summable (fun n => fderiv ℝ (f n) x) :=
    Summable.of_norm_bounded hu (fun n => hb n x hx)
  simp only [SpaceTime.deriv_eq, h.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℝ (Lorentz.Vector.basis i)).hasSum hf.hasSum

/-- Factor multiplying one coordinate component in the diagonal
metric, including the full volume element. -/
def coefficient (S : StaticSphericalMetric) (i j : Idx) (x : SpaceTime 3) :=
  Radial.weight x * (ginvComp S x i i * ginvComp S x j j)

/-- The static metric factor is differentiable on the regular chart
whenever the metric function is differentiable. -/
theorem coeff_diff (hx : x ∈ regular S) (hf : DifferentiableAt ℝ S.metricFn (radius x))
    (i j : Idx) : DifferentiableAt ℝ (coefficient S i j) x := by
  have dr : DifferentiableAt ℝ radius x := differentiableAt_coord _ _
  have dp : DifferentiableAt ℝ polar x := differentiableAt_coord _ _
  have dw : DifferentiableAt ℝ Radial.weight x :=
    (dr.pow 2).mul ((Real.differentiableAt_sin.abs hx.2.2).comp x dp)
  have df : DifferentiableAt ℝ (fun y => S.metricFn (radius y)) x := hf.comp x dr
  have dg (u : Idx) : DifferentiableAt ℝ (fun y => ginvComp S y u u) x := by
    rcases u with u | u
    · simp only [ginvComp_tt]
      exact (df.inv hx.2.1).neg
    · fin_cases u
      · exact df
      · exact (dr.pow 2).inv (pow_ne_zero _ hx.1)
      · exact ((dr.pow 2).mul (differentiable_sin_polar_sq x)).inv
          (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ hx.2.2))
  exact dw.mul ((dg i).mul (dg j))

private theorem flux_coeff (S : StaticSphericalMetric) (G : SpaceTime 3 → Tensor)
    (i j : Idx) :
    (fun y => flux Radial.weight (ginvComp S) G y i j) =
      fun y => coefficient S i j y * G y i j := by
  funext y
  simp only [flux, raised, coefficient, mul_assoc]

/-- Termwise reconstruction preserves both ordered Maxwell equations.
The input solutions can have different frequencies and angular modes. -/
theorem Normal.vacuum (h : Normal s F) (ho : IsOpen s) (hc : IsPreconnected s)
    (hv : ∀ n, ∀ y ∈ s, Vacuum S (F n) y)
    (hx : x ∈ s) (hr : x ∈ regular S) (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    Vacuum S (series F) x := by
  obtain ⟨x₀, h₀, hs⟩ := h.point
  have d (i j : Idx) := diff_series (f := fun n y => F n y i j) ho hc
    (fun n y hy => (hv n y hy).diff i j) h₀ (hs i j) (h.bound i j) hx
  have D (i j k : Idx) : HasSum (fun n => ∂_ i (fun y => F n y j k) x)
      (∂_ i (fun y => series F y j k) x) := (d j k).2.2 i
  have E (i j : Idx) : HasSum
      (fun n => ∂_ i (fun y => flux Radial.weight (ginvComp S) (F n) y i j) x)
      (∂_ i (fun y => flux Radial.weight (ginvComp S) (series F) y i j) x) := by
    have g := coeff_diff hr hf i j
    simp only [flux_coeff, fun n => deriv_mul_at i g ((hv n x hx).diff i j)]
    have ds : DifferentiableAt ℝ (fun y => series F y i j) x := (d i j).2.1
    rw [deriv_mul_at i g ds]
    exact (((d i j).1.hasSum.mul_left _).add ((D i i j).mul_left _))
  refine ⟨?_, fun i j => (d i j).2.1, ?_, ?_, ?_⟩
  · intro y i j
    unfold series
    rw [← tsum_neg]
    exact tsum_congr fun n => (hv n x hx).skew y i j
  · intro i j
    rw [flux_coeff]
    exact (coeff_diff hr hf i j).mul (d i j).2.1
  · intro i j k
    have a := ((D i j k).add (D j k i)).add (D k i j)
    exact a.unique (by simpa only [fun n => (hv n x hx).bianchi i j k] using
      (hasSum_zero (β := ι) (α := ℝ)))
  · intro j
    have a : HasSum
        (fun n => divergence (flux Radial.weight (ginvComp S) (F n)) x j)
        (divergence (flux Radial.weight (ginvComp S) (series F)) x j) :=
      hasSum_sum (f := fun i n => ∂_ i
        (fun y => flux Radial.weight (ginvComp S) (F n) y i j) x) (fun i _ => E i j)
    exact a.unique (by simpa only [fun n => (hv n x hx).maxwell j] using
      (hasSum_zero (β := ι) (α := ℝ)))

end PhyslibElectromagnetism.Curved.SphericalWave
