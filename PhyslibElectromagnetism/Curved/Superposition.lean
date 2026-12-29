/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HodgeSphere
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Superposition of polarised spherical waves

Finite sums commute with the Maxwell operator on the regular chart,
including when both parities, all azimuthal orders or different time
frequencies occur at once. The differentiated field density retains
the metric and volume factors. The same proof also covers fields that
are not supplied through a potential.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)

variable {F G : SpaceTime 3 → Tensor} {x : SpaceTime 3} {S : StaticSphericalMetric}

private theorem inverse_diff (hx : x ∈ regular S)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (i : Idx) :
    DifferentiableAt ℝ (fun y => ginvComp S y i i) x := by
  have dr : DifferentiableAt ℝ radius x := differentiableAt_coord _ _
  have df : DifferentiableAt ℝ (fun y => S.metricFn (radius y)) x := hf.comp x dr
  rcases i with i | i
  · simp only [ginvComp_tt]
    exact (df.inv hx.2.1).neg
  · fin_cases i
    · exact df
    · change DifferentiableAt ℝ (fun y => ginvComp S y θ₂ θ₂) x
      simp only [ginvComp_thetatheta]
      exact (dr.pow 2).inv (pow_ne_zero _ hx.1)
    · change DifferentiableAt ℝ (fun y => ginvComp S y φ₃ φ₃) x
      simp only [ginvComp_phiphi]
      exact ((dr.pow 2).mul (differentiable_sin_polar_sq x)).inv
        (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ hx.2.2))

/-- A C² potential with vanishing Maxwell divergence defines a vacuum
solution on a regular static chart with differentiable lapse factor. -/
theorem of_potential {A : SpaceTime 3 → Form}
    (hx : x ∈ regular S) (hf : DifferentiableAt ℝ S.metricFn (radius x))
    (hA : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x)
    (hd : ∀ j, divergence (flux Radial.weight (ginvComp S) (field A)) x j = 0) :
    Vacuum S (field A) x := by
  have d (i j : Idx) : DifferentiableAt ℝ (fun y => field A y i j) x :=
    (deriv_differentiableAt i (hA j)).sub (deriv_differentiableAt j (hA i))
  refine ⟨field_skew A, d, ?_, bianchi hA, hd⟩
  intro i j
  have dr : DifferentiableAt ℝ radius x := differentiableAt_coord _ _
  have dp : DifferentiableAt ℝ polar x := differentiableAt_coord _ _
  have dw : DifferentiableAt ℝ Radial.weight x :=
    (dr.pow 2).mul ((Real.differentiableAt_sin.abs hx.2.2).comp x dp)
  simp only [flux, raised]
  exact dw.mul (((inverse_diff hx hf i).mul (inverse_diff hx hf j)).mul (d i j))

/-- Sum of two solutions. -/
theorem Vacuum.add (h : Vacuum S F x) (g : Vacuum S G x) : Vacuum S (F+G) x := by
  let H := flux Radial.weight (ginvComp S)
  have hf (y : SpaceTime 3) (i j : Idx) :
      H (F+G) y i j = H F y i j + H G y i j := by
    simp only [H, flux, raised, Pi.add_apply, mul_add]
  refine ⟨fun y i j => ?_, fun i j => (h.diff i j).add (g.diff i j), ?_, ?_, ?_⟩
  · change F y i j + G y i j = -(F y j i + G y j i)
    rw [h.skew y i j, g.skew y i j, neg_add]
  · intro i j
    change DifferentiableAt ℝ (fun y => H (F+G) y i j) x
    simp only [hf]
    exact (h.diffFlux i j).add (g.diffFlux i j)
  · intro i j k
    simp only [Pi.add_apply, deriv_add_at _ (h.diff _ _) (g.diff _ _)]
    linarith only [h.bianchi i j k, g.bianchi i j k]
  · intro j
    change divergence (H (F+G)) x j = _
    simp only [divergence, hf]
    simp only [H, deriv_add_at _ (h.diffFlux _ _) (g.diffFlux _ _),
      Finset.sum_add_distrib]
    change divergence (flux Radial.weight (ginvComp S) F) x j +
      divergence (flux Radial.weight (ginvComp S) G) x j = 0
    rw [h.maxwell, g.maxwell, add_zero]

/-- Multiplication by a constant real amplitude. -/
theorem Vacuum.scale (h : Vacuum S F x) (c : ℝ) : Vacuum S (c • F) x := by
  let H := flux Radial.weight (ginvComp S)
  have hf (y : SpaceTime 3) (i j : Idx) :
      H (c • F) y i j = c * H F y i j := by
    simp only [H, flux, raised, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun y i j => ?_, fun i j => (h.diff i j).const_mul c, ?_, ?_, ?_⟩
  · change c * F y i j = -(c * F y j i)
    rw [h.skew y i j, mul_neg]
  · intro i j
    change DifferentiableAt ℝ (fun y => H (c • F) y i j) x
    simp only [hf]
    exact (h.diffFlux i j).const_mul c
  · intro i j k
    simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_at _ _ (h.diff _ _),
      ← mul_add]
    exact mul_eq_zero_of_right c (h.bianchi i j k)
  · intro j
    change divergence (H (c • F)) x j = _
    simp only [divergence, hf]
    simp only [H, deriv_const_mul_at _ _ (h.diffFlux _ _),
      ← Finset.mul_sum]
    exact mul_eq_zero_of_right c (h.maxwell j)

/-- Superposition over an arbitrary finite set of solutions. -/
theorem vacuum_sum {ι : Type*} {f : ι → SpaceTime 3 → Tensor} (s : Finset ι)
    (h : ∀ i ∈ s, Vacuum S (f i) x) : Vacuum S (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    constructor
    · simp
    · exact fun _ _ => differentiableAt_const _
    · intro i j
      simp [flux, raised, differentiableAt_const]
    · simp [closed, deriv_const_at]
    · simp [divergence, flux, raised, deriv_const_at]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Duality rotation by a constant angle, with electric and magnetic
parity interchanged at a quarter turn. -/
def rotate (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor) (α : ℝ) :=
  Real.cos α • F + Real.sin α • star S F

/-- A duality rotation preserves both vacuum equations. -/
theorem Vacuum.rotate (h : Vacuum S F x) (hx : x ∈ regular S)
    (hf : ContinuousAt S.metricFn (radius x)) (α : ℝ) :
    Vacuum S (SphericalWave.rotate S F α) x :=
  (h.scale _).add ((h.star hx hf).scale _)

end PhyslibElectromagnetism.Curved.SphericalWave
