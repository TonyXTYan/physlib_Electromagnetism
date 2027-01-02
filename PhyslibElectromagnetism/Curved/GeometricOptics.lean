/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.LinearCombination

/-!
# Geometric optics from the vacuum Maxwell residual

In a smooth chart, consider a real potential a sin(ωS + δ)/ω with fixed
amplitude and phase. The frequency scale ω tends to +∞. We test both
quadratures at the event of interest. This is a single-phase expansion
away from caustics. The hypothesis is decay of the actual densitised
Maxwell residual. We compute its coefficients by differentiating the wave.

The ray convention follows GRKit's grkit-metric/src/metric.rs,
`geodesic_rhs`, with signature (−,+,+,+), G = c = 1. In particular
p is a covector, the ray velocity is g⁻¹p and E = −p₀. Physlib provides
the chart derivatives and equality of mixed partials. The link from
the Maxwell residual to the Hamiltonian equations is developed here.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.GeometricOptics

open scoped SpaceTime Topology
open Finset Filter

/-- A local smooth wave profile and background. The inverse metric gi
and density w = √(−det g) enter independently. The expansion itself
needs no signature assumption. -/
structure Beam where
  S : SpaceTime 3 → ℝ
  a : SpaceTime 3 → Form
  w : SpaceTime 3 → ℝ
  gi : SpaceTime 3 → Tensor
  phase : ContDiff ℝ 2 S
  amplitude (i : Idx) : ContDiff ℝ 2 (fun x => a x i)
  volume : Differentiable ℝ w
  metric (i j : Idx) : Differentiable ℝ (fun x => gi x i j)

namespace Beam

variable (B : Beam)

/-- Wave covector dS. -/
def p (x : SpaceTime 3) (i : Idx) := ∂_ i B.S x

/-- Contravariant ray velocity. -/
def v (x : SpaceTime 3) (i : Idx) := ∑ j, B.gi x i j * B.p x j

/-- Raised polarisation amplitude. -/
def u (x : SpaceTime 3) (i : Idx) := ∑ j, B.gi x i j * B.a x j

/-- Real potential. The additive phase is chosen to be δ at x₀. -/
def wave (x₀ : SpaceTime 3) (ω δ : ℝ) (x : SpaceTime 3) (j : Idx) :=
  B.a x j * (ω⁻¹ * Real.sin (ω * (B.S x - B.S x₀) + δ))

/-- Leading contravariant field density w(v ∧ u). -/
def H (x : SpaceTime 3) (i j : Idx) :=
  B.w x * (B.v x i * B.u x j - B.u x i * B.v x j)

/-- Subleading field density from the amplitude gradient. -/
def D := flux B.w B.gi (field B.a)

/-- Actual source-free equation evaluated on the oscillating potential. -/
def residual (x : SpaceTime 3) (j : Idx) (ω δ : ℝ) :=
  divergence (flux B.w B.gi (field (B.wave x ω δ))) x j

private theorem dp (i : Idx) : Differentiable ℝ (fun x => B.p x i) :=
  SpaceTime.differentiable_deriv i _ B.phase

private theorem da (i : Idx) : Differentiable ℝ (fun x => B.a x i) :=
  (B.amplitude i).differentiable (by decide)

private theorem dv (i : Idx) : Differentiable ℝ (fun x => B.v x i) := by
  unfold v
  exact Differentiable.fun_sum (fun j _ => (B.metric i j).mul (B.dp j))

private theorem du (i : Idx) : Differentiable ℝ (fun x => B.u x i) := by
  unfold u
  exact Differentiable.fun_sum (fun j _ => (B.metric i j).mul (B.da j))

private theorem dH (i j : Idx) : Differentiable ℝ (fun x => B.H x i j) :=
  B.volume.mul (((B.dv i).mul (B.du j)).sub ((B.du i).mul (B.dv j)))

private theorem dD (i j : Idx) : Differentiable ℝ (fun x => B.D x i j) := by
  unfold D flux raise field curl
  exact B.volume.mul (Differentiable.fun_sum (fun k _ =>
    Differentiable.fun_sum (fun l _ => ((B.metric i k).mul (B.metric j l)).mul
      ((SpaceTime.differentiable_deriv k _ (B.amplitude l)).sub
        (SpaceTime.differentiable_deriv l _ (B.amplitude k))))))

private theorem phase_deriv (x₀ x : SpaceTime 3) (ω δ : ℝ) :
    HasFDerivAt (fun y => ω * (B.S y - B.S x₀) + δ) (ω • fderiv ℝ B.S x) x :=
  ((((B.phase.differentiable (by decide)) x).hasFDerivAt.sub_const _).const_mul ω).add_const _

/-- Exact two-term expansion of the exterior derivative. -/
theorem wave_field (x₀ x : SpaceTime 3) {ω : ℝ} (hω : ω ≠ 0) (δ : ℝ) (i j : Idx) :
    let φ := ω * (B.S x - B.S x₀) + δ
    field (B.wave x₀ ω δ) x i j =
      (B.p x i * B.a x j - B.p x j * B.a x i) * Real.cos φ +
        field B.a x i j * (ω⁻¹ * Real.sin φ) := by
  have h (m : Idx) := ((B.da m x).hasFDerivAt.fun_mul
    ((B.phase_deriv x₀ x ω δ).sin.const_mul ω⁻¹)).fderiv
  dsimp only [field, curl, wave, p, SpaceTime.deriv]
  rw [h j, h i]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Raising both indices and multiplying by the volume factor gives
the two field densities H and D, without differentiating the metric yet. -/
theorem wave_flux (x₀ : SpaceTime 3) {ω : ℝ} (hω : ω ≠ 0) (δ : ℝ) :
    flux B.w B.gi (field (B.wave x₀ ω δ)) = fun x i j =>
      let φ := ω * (B.S x - B.S x₀) + δ
      B.H x i j * Real.cos φ + B.D x i j * (ω⁻¹ * Real.sin φ) := by
  funext x i j
  dsimp only [H, D, flux, raise, v, u]
  simp only [sum_mul]
  simp only [B.wave_field _ _ hω, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

/-- Principal Maxwell coefficient. -/
def principal (x : SpaceTime 3) (j : Idx) := ∑ i, B.p x i * B.H x i j

/-- The next coefficient includes derivatives of the metric and density. -/
def transport (x : SpaceTime 3) (j : Idx) :=
  divergence B.H x j + ∑ i, B.p x i * B.D x i j

/-- Exact residual at every nonzero frequency, with its remainder. -/
theorem expansion (x : SpaceTime 3) (j : Idx) {ω : ℝ} (hω : ω ≠ 0) (δ : ℝ) :
    B.residual x j ω δ =
      -ω * Real.sin δ * B.principal x j + Real.cos δ * B.transport x j +
        (ω⁻¹ * Real.sin δ) * divergence B.D x j := by
  unfold residual
  rw [B.wave_flux _ hω]
  unfold transport principal divergence
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := B.phase_deriv x x ω δ
  have hd := (((B.dH i j x).hasFDerivAt.fun_mul h.cos).fun_add
    ((B.dD i j x).hasFDerivAt.fun_mul (h.sin.const_mul ω⁻¹))).fderiv
  simp only [SpaceTime.deriv, p, hd, add_apply,
    smul_apply, smul_eq_mul, sub_self, mul_zero, zero_add]
  field_simp
  ring

/-- The densitised current required by this wave tends to zero in
each quadrature. No assumption is made about the coefficients. -/
def Vacuum (x : SpaceTime 3) : Prop :=
  ∀ j δ, Tendsto (fun ω => B.residual x j ω δ) atTop (𝓝 0)

variable {B} {x : SpaceTime 3}

/-- Necessary and sufficient conditions for a vanishing residual.
The component in phase gives transport and the quadrature component
gives the principal symbol. -/
theorem vacuum_iff : B.Vacuum x ↔
    (∀ j, B.principal x j = 0) ∧ (∀ j, B.transport x j = 0) := by
  have small (j : Idx) (δ : ℝ) :
      Tendsto (fun ω : ℝ => (ω⁻¹ * Real.sin δ) * divergence B.D x j) atTop (𝓝 0) := by
    have h : Tendsto (fun ω : ℝ => Real.sin δ * divergence B.D x j / ω) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact h.congr (fun ω => by ring)
  constructor
  · intro h
    constructor
    · intro j
      have e := ((h j (Real.pi/2)).sub (small j (Real.pi/2))).div_atTop tendsto_id
      have lim : Tendsto (fun _ : ℝ => -B.principal x j) atTop (𝓝 0) := by
        apply e.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        simp only [id, B.expansion x j hω.ne', Real.sin_pi_div_two, Real.cos_pi_div_two]
        field_simp
        ring
      exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim)
    · intro j
      have lim : Tendsto (fun _ : ℝ => B.transport x j) atTop (𝓝 0) := by
        apply (h j 0).congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        simp [B.expansion x j hω.ne']
      exact tendsto_nhds_unique tendsto_const_nhds lim
  · rintro ⟨hp,ht⟩ j δ
    apply (small j δ).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    simp [B.expansion x j hω.ne', hp, ht]

/-- Exclude nodes and pure-gauge leading potentials by testing the
leading electromagnetic field density itself. -/
def Lit (B : Beam) (x : SpaceTime 3) := ∃ i j, B.H x i j ≠ 0

/-- A nonzero field satisfying the leading Maxwell equation has null
wave covector and transverse polarisation. -/
theorem null_transverse (h : ∀ j, B.principal x j = 0) (lit : B.Lit x) :
    (∑ i, B.p x i * B.v x i) = 0 ∧ (∑ i, B.p x i * B.u x i) = 0 := by
  obtain ⟨i,j,nz⟩ := lit
  have eq (l : Idx) : B.w x * ((∑ m, B.p x m * B.v x m) * B.u x l -
      (∑ m, B.p x m * B.u x m) * B.v x l) = 0 := by
    rw [← h l]
    simp only [principal, H, sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  constructor
  · apply mul_right_cancel₀ nz
    rw [zero_mul, H]
    linear_combination B.v x i * eq j - B.v x j * eq i
  · apply mul_right_cancel₀ nz
    rw [zero_mul, H]
    linear_combination B.u x i * eq j - B.u x j * eq i

/-- An illuminated, asymptotically source-free neighbourhood in the chart. -/
def Region (B : Beam) (x : SpaceTime 3) :=
  ∀ᶠ y in 𝓝 x, B.Vacuum y ∧ B.Lit y

private theorem zero_deriv {f g : SpaceTime 3 → Form}
    (hf : ∀ i, Differentiable ℝ (fun y => f y i))
    (hg : ∀ i, Differentiable ℝ (fun y => g y i))
    (h : ∀ᶠ y in 𝓝 x, (∑ i, f y i * g y i) = 0) (j : Idx) :
    (∑ i, (f x i * ∂_ j (fun y => g y i) x + g x i * ∂_ j (fun y => f y i) x)) = 0 := by
  have he : (fun y => ∑ i, f y i * g y i) =ᶠ[𝓝 x] fun _ => 0 := h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (A := fun i y => f y i * g y i)
    (fun i _ => (hf i x).mul (hg i x)), fderiv_fun_const] at hd
  have e := congrArg (fun L : SpaceTime 3 →L[ℝ] ℝ => L (Lorentz.Vector.basis j)) hd
  simpa only [SpaceTime.deriv, sum_apply, fderiv_fun_mul (hf _ x) (hg _ x),
    add_apply, smul_apply, smul_eq_mul, zero_apply, Pi.zero_apply] using e

/-- Covariant metric on the chart. The inverse identity is only
required locally, so a chart singularity elsewhere is harmless. -/
structure Metric (B : Beam) (x : SpaceTime 3) where
  g : SpaceTime 3 → Tensor
  smooth (i j : Idx) : Differentiable ℝ (fun y => g y i j)
  symm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i
  dual (i j : Idx) : B.gi x i j = B.gi x j i
  inverse : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ l, g y i l * B.gi y l j) = if i = j then 1 else 0

variable (M : Metric B x)

private theorem lower (b : SpaceTime 3 → Form) (i : Idx) :
    (fun y => ∑ l, M.g y i l * (∑ j, B.gi y l j * b y j)) =ᶠ[𝓝 x] fun y => b y i := by
  filter_upwards [M.inverse] with y hy
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, hy]

private theorem lower_deriv {b z : SpaceTime 3 → Form}
    (hz : ∀ i, Differentiable ℝ (fun y => z y i)) (i j : Idx)
    (e : (fun y => ∑ l, M.g y i l * z y l) =ᶠ[𝓝 x] fun y => b y i) :
    ∂_ j (fun y => b y i) x = ∑ l, (M.g x i l * ∂_ j (fun y => z y l) x +
      z x l * ∂_ j (fun y => M.g y i l) x) := by
  unfold SpaceTime.deriv
  rw [← e.fderiv_eq (𝕜 := ℝ), fderiv_fun_sum (A := fun l y => M.g y i l * z y l)
    (fun l _ => (M.smooth i l x).mul (hz l x)), sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_mul (M.smooth i l x) (hz l x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem lower_p (i j : Idx) :
    ∂_ j (fun y => B.p y i) x = ∑ l, (M.g x i l * ∂_ j (fun y => B.v y l) x +
      B.v x l * ∂_ j (fun y => M.g y i l) x) :=
  lower_deriv M B.dv i j (lower M B.p i)

private theorem symmetric_p (i j : Idx) :
    ∂_ i (fun y => B.p y j) x = ∂_ j (fun y => B.p y i) x :=
  congrFun (SpaceTime.deriv_commute i j B.S B.phase) x

/-- Momentum derivative on GRKit's affine geodesic right-hand side. -/
def force (j : Idx) :=
  (∑ i, ∑ l, ∂_ j (fun y => M.g y i l) x * B.v x i * B.v x l) / 2

/-- The Maxwell eikonal enforces Hamilton's momentum equation. In
particular cyclic coordinates have constant momentum along the ray. -/
theorem geodesic (h : B.Region x) (j : Idx) :
    (∑ i, B.v x i * ∂_ i (fun y => B.p y j) x) = force M j := by
  have he := zero_deriv B.dp B.dv
    (h.mono (fun _ hy => (null_transverse (vacuum_iff.mp hy.1).1 hy.2).1)) j
  have hm : (∑ i, B.v x i * ∂_ j (fun y => B.p y i) x) =
      (∑ i, B.p x i * ∂_ j (fun y => B.v y i) x) + 2 * force M j := by
    have hp (i : Idx) : B.p x i = ∑ l, M.g x i l * B.v x l := (lower M B.p i).eq_of_nhds.symm
    unfold force
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [lower_p M, hp, mul_sum, sum_mul, mul_add, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [M.symm.self_of_nhds l i]; ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [sum_add_distrib] at he
  simp only [symmetric_p (B := B) _ j]
  linarith only [he, hm]

/-- The tangent vector corresponding to GRKit's first four ordinary
differential equations dxⁱ/dλ = vⁱ. -/
def tangent (B : Beam) (x : SpaceTime 3) : SpaceTime 3 :=
  ∑ i : Idx, B.v x i • Lorentz.Vector.basis i

/-- Every integral curve of the raised phase gradient follows the
remaining four GRKit equations for its covariant momentum. -/
theorem momentum {γ : ℝ → SpaceTime 3} {t : ℝ}
    (N : Metric B (γ t)) (h : B.Region (γ t))
    (ray : HasDerivAt γ (B.tangent (γ t)) t) (j : Idx) :
    HasDerivAt (fun s => B.p (γ s) j) (force N j) t := by
  apply (((B.dp j _).hasFDerivAt).comp_hasDerivAt t ray).congr_deriv
  rw [← geodesic N h]
  simp only [tangent, map_sum, map_smul, smul_eq_mul, SpaceTime.deriv]

/-- Divergence times the volume density. -/
def divW (B : Beam) (z : SpaceTime 3 → Form) (x : SpaceTime 3) :=
  ∑ i, ∂_ i (fun y => B.w y * z y i) x

private theorem divH (j : Idx) :
    divergence B.H x j = B.divW B.v x * B.u x j - B.divW B.u x * B.v x j +
      B.w x * ∑ i, (B.v x i * ∂_ i (fun y => B.u y j) x -
        B.u x i * ∂_ i (fun y => B.v y j) x) := by
  unfold divergence divW
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eh : (fun y => B.H y i j) =
      fun y => (B.w y * B.v y i) * B.u y j - (B.w y * B.u y i) * B.v y j := by
    funext y
    unfold H
    ring
  have hv := ((B.volume x).mul (B.dv i x)).hasFDerivAt
  have hu := ((B.volume x).mul (B.du i x)).hasFDerivAt
  rw [eh]
  have hd := ((hv.fun_mul (B.du j x).hasFDerivAt).fun_sub
    (hu.fun_mul (B.dv j x).hasFDerivAt)).fderiv
  simp only [Pi.mul_apply] at hd
  simp only [SpaceTime.deriv, hd, sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring!

private theorem lower_a (i j : Idx) :
    ∂_ j (fun y => B.a y i) x = ∑ l, (M.g x i l * ∂_ j (fun y => B.u y l) x +
      B.u x l * ∂_ j (fun y => M.g y i l) x) :=
  lower_deriv M B.du i j (lower M B.a i)

private theorem lower_D (j : Idx) :
    (∑ l, M.g x j l * ∑ i, B.p x i * B.D x i l) =
      B.w x * ∑ i, B.v x i * field B.a x i j := by
  have e (l : Idx) : (∑ i, B.p x i * B.D x i l) =
      ∑ b, B.gi x l b * (B.w x * ∑ a, B.v x a * field B.a x a b) := by
    unfold D flux raise v
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    have swap (a : Idx) :
        (∑ i, ∑ b, B.p x i * (B.w x * (B.gi x i a * B.gi x l b * field B.a x a b))) =
        ∑ b, ∑ i, B.gi x l b * (B.w x * (B.gi x a i * B.p x i * field B.a x a b)) := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by rw [M.dual i a]; ring
    simp only [swap]
    rw [sum_comm]
  simp only [e]
  exact (lower M (fun y b => B.w y * ∑ a, B.v y a * field B.a y a b) j).eq_of_nhds

/-- The metric-lowered derivative of the polarisation vector along
the ray. The three derivatives of g are twice the Christoffel symbol
of the first kind, in GRKit's convention. -/
def parallel (j : Idx) :=
  ∑ i, ∑ l, B.v x i * (M.g x j l * ∂_ i (fun y => B.u y l) x +
    (∂_ i (fun y => M.g y j l) x + ∂_ l (fun y => M.g y j i) x -
      ∂_ j (fun y => M.g y i l) x) * B.u x l / 2)

private theorem mixed (h : B.Region x) (j : Idx) :
    (∑ i, B.v x i * ∂_ j (fun y => B.a y i) x) =
    (∑ i, ∑ l, B.v x i * B.u x l * ∂_ j (fun y => M.g y i l) x) -
    (∑ i, B.u x i * ∂_ i (fun y => B.p y j) x) := by
  have he := zero_deriv B.dp B.du
    (h.mono (fun _ hy => (null_transverse (vacuum_iff.mp hy.1).1 hy.2).2)) j
  rw [sum_add_distrib] at he
  simp only [symmetric_p (B := B) _ j]
  have hp (i : Idx) : B.p x i = ∑ l, M.g x i l * B.v x l := (lower M B.p i).eq_of_nhds.symm
  rw [show (∑ i, B.u x i * ∂_ j (fun y => B.p y i) x) =
    -(∑ i, B.p x i * ∂_ j (fun y => B.u y i) x) by linarith only [he], sub_neg_eq_add, add_comm]
  simp only [lower_a M, hp, mul_sum, sum_mul, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [M.symm.self_of_nhds l i]; ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

private theorem double_parallel (h : B.Region x) (j : Idx) :
    (∑ l, M.g x j l * ∑ i, (B.v x i * ∂_ i (fun y => B.u y l) x -
      B.u x i * ∂_ i (fun y => B.v y l) x)) +
      (∑ i, B.v x i * field B.a x i j) = 2 * parallel M j := by
  have swap : (∑ i, B.u x i * ∂_ i (fun y => B.p y j) x) =
      ∑ i, ∑ l, B.u x l * (M.g x j i * ∂_ l (fun y => B.v y i) x +
        B.v x i * ∂_ l (fun y => M.g y j i) x) := by
    simp only [lower_p M, mul_sum]
    rw [sum_comm]
  have swap2 : (∑ l, M.g x j l * ∑ i, (B.v x i * ∂_ i (fun y => B.u y l) x -
      B.u x i * ∂_ i (fun y => B.v y l) x)) =
      (∑ i, ∑ l, (B.v x i * (M.g x j l * ∂_ i (fun y => B.u y l) x) -
      B.u x l * (M.g x j i * ∂_ l (fun y => B.v y i) x))) := by
    simp only [mul_sum, mul_sub, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [swap2]
  unfold field curl
  simp only [mul_sub, sum_sub_distrib]
  rw [mixed M h j, swap]
  simp only [lower_a M j, parallel, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

/-- Polarisation transport in arbitrary coordinates. The only deviation
from parallel transport after geometric dilution lies in the direction
p, invisible to p ∧ a. In Lorenz gauge div(wu) = 0 that term vanishes. -/
theorem polarisation (h : B.Region x) (j : Idx) :
    2 * B.w x * parallel M j + B.divW B.v x * B.a x j =
      B.divW B.u x * B.p x j := by
  have ht := (vacuum_iff.mp h.self_of_nhds.1).2
  have eq : (∑ l, M.g x j l * B.transport x l) = 0 := by simp [ht]
  simp only [transport, mul_add, sum_add_distrib] at eq
  rw [lower_D M j] at eq
  have hw : (∑ l, M.g x j l * divergence B.H x l) =
      B.divW B.v x * B.a x j - B.divW B.u x * B.p x j +
      B.w x * ∑ l, M.g x j l * ∑ i, (B.v x i * ∂_ i (fun y => B.u y l) x -
        B.u x i * ∂_ i (fun y => B.v y l) x) := by
    have hp : B.p x j = ∑ l, M.g x j l * B.v x l := (lower M B.p j).eq_of_nhds.symm
    have ha : B.a x j = ∑ l, M.g x j l * B.u x l := (lower M B.a j).eq_of_nhds.symm
    rw [hp, ha]
    simp only [divH, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by simp only [← mul_sum]; ring
  rw [hw] at eq
  linear_combination eq - B.w x * double_parallel M h j

/-- Squared polarisation norm, proportional to the photon intensity. -/
def intensity (B : Beam) (x : SpaceTime 3) := ∑ i, B.a x i * B.u x i

private theorem dI : Differentiable ℝ B.intensity :=
  Differentiable.fun_sum (fun i _ => (B.da i).mul (B.du i))

private theorem parallel_norm (i : Idx) :
    ∂_ i B.intensity x =
      2 * ∑ j, ∑ l, B.u x j * (M.g x j l * ∂_ i (fun y => B.u y l) x +
        (∂_ i (fun y => M.g y j l) x + ∂_ l (fun y => M.g y j i) x -
          ∂_ j (fun y => M.g y i l) x) * B.u x l / 2) := by
  have ds (l j : Idx) : ∂_ j (fun y => M.g y l i) x = ∂_ j (fun y => M.g y i l) x := by
    have e : (fun y => M.g y l i) =ᶠ[𝓝 x] fun y => M.g y i l :=
      M.symm.mono (fun _ h => h l i)
    rw [SpaceTime.deriv, SpaceTime.deriv, e.fderiv_eq]
  have ha (j : Idx) : B.a x j = ∑ l, M.g x j l * B.u x l := (lower M B.a j).eq_of_nhds.symm
  have hI : ∂_ i B.intensity x =
      ∑ j, (B.a x j * ∂_ i (fun y => B.u y j) x + B.u x j * ∂_ i (fun y => B.a y j) x) := by
    unfold intensity SpaceTime.deriv
    rw [fderiv_fun_sum (A := fun j y => B.a y j * B.u y j)
      (fun j _ => (B.da j x).mul (B.du j x)), sum_apply]
    simp only [fderiv_fun_mul (B.da _ x) (B.du _ x), add_apply, smul_apply, smul_eq_mul]
  rw [hI]
  let R (j l : Idx) := B.u x j * (M.g x j l * ∂_ i (fun y => B.u y l) x +
    (∂_ i (fun y => M.g y j l) x + ∂_ l (fun y => M.g y j i) x -
      ∂_ j (fun y => M.g y i l) x) * B.u x l / 2)
  have sw : (2 * ∑ j, ∑ l, R j l) = ∑ j, ∑ l, (R j l + R l j) := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun l j => R j l)]
  rw [sw]
  simp only [ha, lower_a M, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have dg : ∂_ i (fun y => M.g y l j) x = ∂_ i (fun y => M.g y j l) x := by
    have e : (fun y => M.g y l j) =ᶠ[𝓝 x] fun y => M.g y j l :=
      M.symm.mono (fun _ h => h l j)
    rw [SpaceTime.deriv, SpaceTime.deriv, e.fderiv_eq]
  dsimp only [R]
  rw [M.symm.self_of_nhds l j, dg, ds, ds]
  ring

include M in
/-- The photon current is conserved. This is the density equation
∂ᵢ(w I vⁱ) = 0, also valid when the longitudinal gauge term is nonzero. -/
theorem photon_current (h : B.Region x) :
    B.divW (fun y i => B.intensity y * B.v y i) x = 0 := by
  have htr := (null_transverse (vacuum_iff.mp h.self_of_nhds.1).1 h.self_of_nhds.2).2
  have eq : 2 * B.w x * (∑ j, B.u x j * parallel M j) +
      B.divW B.v x * B.intensity x = 0 := by
    have aux : 2 * B.w x * (∑ j, B.u x j * parallel M j) +
        B.divW B.v x * B.intensity x = B.divW B.u x * ∑ j, B.p x j * B.u x j := by
      unfold intensity
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by linear_combination B.u x j * polarisation M h j
    rw [aux, htr, mul_zero]
  have pn : 2 * (∑ j, B.u x j * parallel M j) =
      (∑ i, B.v x i * ∂_ i B.intensity x) := by
    simp only [parallel, parallel_norm M, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun l _ => by ring
  rw [mul_right_comm, pn] at eq
  rw [← eq]
  unfold divW
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (fun y => B.w y * (B.intensity y * B.v y i)) =
      (fun y => B.intensity y * (B.w y * B.v y i)) := by funext y; ring
  rw [he]
  unfold SpaceTime.deriv
  rw [fderiv_fun_mul (d := fun y => B.w y * B.v y i) (dI (B := B) x) ((B.volume x).mul (B.dv i x))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring!

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

/-- A unit x-polarised plane wave travelling along +z in Minkowski space. -/
def plane : Beam where
  S y := y Z₃ - y T₀
  a _ i := if i = X₁ then 1 else 0
  w _ := 1
  gi _ i j := if i = j then (if i = T₀ then -1 else 1) else 0
  phase := (SpaceTime.contDiff_coord Z₃ 2).sub (SpaceTime.contDiff_coord T₀ 2)
  amplitude _ := contDiff_const
  volume := differentiable_const _
  metric _ _ := differentiable_const _

private theorem plane_p (x : SpaceTime 3) (i : Idx) :
    plane.p x i = (if i = Z₃ then 1 else 0) - (if i = T₀ then 1 else 0) := by
  unfold p plane
  rw [SpaceTime.deriv_sub_at _ (SpaceTime.differentiableAt_coord Z₃ x)
    (SpaceTime.differentiableAt_coord T₀ x)]
  simp [ite_apply]

/-- The plane wave is everywhere illuminated and satisfies both
asymptotic equations. The leading density has nonzero tx component. -/
theorem plane_region (x : SpaceTime 3) : plane.Region x := by
  have pv (y : SpaceTime 3) (i : Idx) : plane.v y i =
      (if i = T₀ then -1 else 1) *
      ((if i = Z₃ then 1 else 0) - (if i = T₀ then 1 else 0)) := by
    simp only [v, plane_p]
    simp [plane, ite_mul]
  have pu (y : SpaceTime 3) (i : Idx) : plane.u y i =
      (if i = T₀ then -1 else 1) * (if i = X₁ then 1 else 0) := by
    simp [u, plane]
  refine Eventually.of_forall (fun y => ⟨vacuum_iff.mpr ⟨?_, ?_⟩, T₀, X₁, ?_⟩)
  · intro j
    simp only [principal, H, plane_p, pv, pu, Fintype.sum_sum_type, Fin.sum_univ_succ]
    norm_num
    split_ifs <;> ring
  · intro j
    have hz : field plane.a y = fun _ _ => 0 := by
      funext i k
      simp [field, curl, plane, SpaceTime.deriv_const_at]
    have hw : plane.w = fun _ => 1 := rfl
    simp [transport, divergence, D, flux, raise, hz, H, hw, pv, pu, SpaceTime.deriv_const_at]
  · simp [H, pv, pu, show ∀ y, plane.w y = 1 from fun _ => rfl]

/-- The flat metric provides the inverse data required for geodesic
motion and transport at every event of the example. -/
def planeMetric (x : SpaceTime 3) : plane.Metric x where
  g := plane.gi
  smooth := plane.metric
  symm := Eventually.of_forall (fun _ i j => by
    by_cases e : i = j
    · subst j; rfl
    · simp [plane, e, Ne.symm e])
  dual i j := by
    by_cases e : i = j
    · subst j; rfl
    · simp [plane, e, Ne.symm e]
  inverse := Eventually.of_forall (fun _ i j => by
    simp [plane]
    split_ifs <;> simp_all)

end Beam
end PhyslibElectromagnetism.Curved.GeometricOptics
