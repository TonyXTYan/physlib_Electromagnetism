/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastSpeeds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear characteristic coordinates up to crossing

A bounded initial velocity V determines each ray X(t,ξ) = ξ + t V(ξ).
Surjectivity is unconditional for continuous subluminal V. A positive
lower bound for the spatial Jacobian on one slice implies a unique
footpoint there, as well as differentiability along arbitrary curves
through that slice. No derivatives of the inverse map are assumed.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

/-- Characteristic through the label ξ. -/
def ray (V : ℝ → ℝ) (t ξ : ℝ) := ξ + t * V ξ

/-- A footpoint on the initial slice. Uniqueness is proved in the
pre-crossing region. -/
def foot (V : ℝ → ℝ) (t x : ℝ) := Function.invFun (ray V t) x

/-- Spatial Jacobian of the characteristic map. -/
def jac (V : ℝ → ℝ) (t ξ : ℝ) := 1 + t * _root_.deriv V ξ

variable {V : ℝ → ℝ} {t x δ : ℝ}

/-- A differentiable subluminal velocity profile. -/
structure Causal (V : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ V
  bound : ∀ ξ, |V ξ| < 1

/-- Jacobian lower bound at a single time. -/
def Regular (V : ℝ → ℝ) (t δ : ℝ) : Prop := 0 < δ ∧ ∀ ξ, δ ≤ jac V t ξ

/-- The displacement of a characteristic lies in the light cone. -/
theorem Causal.shift (h : Causal V) (t ξ : ℝ) : |t * V ξ| ≤ |t| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.bound ξ).le

/-- Before or after crossing, at least one ray meets each event. -/
theorem Causal.hit (h : Causal V) (t x : ℝ) : ray V t (foot V t x) = x := by
  apply Function.invFun_eq
  have hc : Continuous (ray V t) := continuous_id.add (continuous_const.mul h.diff.continuous)
  have hab : x - |t| ≤ x + |t| := by linarith [abs_nonneg t]
  have he : x ∈ Icc (ray V t (x - |t|)) (ray V t (x + |t|)) := by
    unfold ray
    constructor
    · linarith [(abs_le.mp (h.shift t (x - |t|))).2]
    · linarith [(abs_le.mp (h.shift t (x + |t|))).1]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hc.continuousOn he
  exact ⟨s, hs⟩

/-- Causality of the domain of dependence. -/
theorem Causal.cone (h : Causal V) (t x : ℝ) : |x - foot V t x| ≤ |t| := by
  have hh := h.hit t x
  unfold ray at hh
  rw [show x - foot V t x = t * V (foot V t x) by linarith]
  exact h.shift _ _

/-- Exact spatial derivative along a ray. -/
theorem Causal.rate (h : Causal V) (t ξ : ℝ) :
    HasDerivAt (ray V t) (jac V t ξ) ξ :=
  (hasDerivAt_id' ξ).fun_add ((h.diff ξ).hasDerivAt.const_mul t)

/-- Uniform lower bound on separation of rays. -/
theorem Causal.separation (h : Causal V) (hr : Regular V t δ) (u v : ℝ) :
    δ * |u - v| ≤ |ray V t u - ray V t v| := by
  have hd (z : ℝ) := (h.rate t z).fun_sub ((hasDerivAt_id' z).const_mul δ)
  have hm := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv]; linarith [hr.2 z])
  rcases le_total u v with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    have hh := hm e
    dsimp only at hh
    linarith [neg_le_abs (ray V t u - ray V t v)]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    have hh := hm e
    dsimp only at hh
    linarith [le_abs_self (ray V t u - ray V t v)]

/-- Footpoints are unique on every regular time slice. -/
theorem Causal.back (h : Causal V) (hr : Regular V t δ) (ξ : ℝ) :
    foot V t (ray V t ξ) = ξ := by
  have hh := h.separation hr (foot V t (ray V t ξ)) ξ
  rw [h.hit, sub_self, abs_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh hr.1))

/-- Explicit spacetime continuity estimate for the footpoint. Only the
base time t must be regular. -/
theorem Causal.estimate (h : Causal V) (hr : Regular V t δ) (s z x : ℝ) :
    |foot V s z - foot V t x| ≤ (|z-x| + |t-s|) / δ := by
  apply (le_div_iff₀ hr.1).mpr
  rw [mul_comm]
  apply (h.separation hr _ _).trans
  rw [h.hit t x]
  have he : ray V t (foot V s z) - x = z-x + (t-s)*V (foot V s z) := by
    have hh := h.hit s z
    unfold ray at hh ⊢
    linarith
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (h.shift _ _))

/-- The inverse characteristic coordinate is continuous at any event
with a regular time slice. -/
theorem Causal.cont (h : Causal V) (hr : Regular V t δ) (x : ℝ) :
    ContinuousAt (Function.uncurry (foot V)) (t,x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ha := (continuous_snd.tendsto (t,x)).sub (tendsto_const_nhds (x := x))
  have hb := (tendsto_const_nhds (x := t)).sub (continuous_fst.tendsto (t,x))
  have hc := (ha.abs.add hb.abs).div_const δ
  simp only [sub_self, abs_zero, add_zero, zero_div] at hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hc
  rw [Real.dist_eq]
  exact h.estimate hr p.1 p.2 x

private theorem mul_vanish {u g : ℝ → ℝ} {s a : ℝ} (du : HasDerivAt u a s)
    (hu : u s = 0) (hg : ContinuousAt g s) :
    HasDerivAt (fun r => u r * g r) (a * g s) s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (du.tendsto_slope.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    (Filter.Eventually.of_forall (fun r => ?_))
  rw [slope_def_field, slope_def_field, hu]
  ring

/-- The inverse characteristic Jacobian gives both derivatives of the
footpoint. The proof differentiates the defining relation along a
curve using the one-variable inverse theorem. -/
theorem Causal.jet (h : Causal V) (hr : Regular V t δ) (x : ℝ) :
    Jet (foot V) t x (-V (foot V t x) / jac V t (foot V t x))
      (1 / jac V t (foot V t x)) := by
  intro u v s a b hu hv du dv
  subst t x
  let g := fun r => foot V (u r) (v r)
  have hg : ContinuousAt g s :=
    (h.cont hr (v s)).comp (f := fun r => (u r, v r))
      (du.continuousAt.prodMk dv.continuousAt)
  have hv' : ContinuousAt (fun r => V (g r)) s := (h.diff _).continuousAt.comp hg
  have ht := mul_vanish (du.const_sub (u s)) (sub_self _) hv'
  have hJ := hr.1.trans_le (hr.2 (g s))
  have he : ray V (u s) ∘ g =ᶠ[𝓝 s] fun r => v r + (u s - u r) * V (g r) := by
    refine Filter.Eventually.of_forall (fun r => ?_)
    change ray V (u s) (g r) = _
    have hh : ray V (u r) (g r) = v r := h.hit _ _
    unfold ray at *
    linarith
  convert HasDerivAt.of_comp_left hg (h.rate _ _) (dv.fun_add ht) hJ.ne' he using 1
  dsimp only [g]
  ring


end PhyslibElectromagnetism.Curved.Fast
