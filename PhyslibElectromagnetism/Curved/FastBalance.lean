/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastState
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Differentiating the magnetic stress currents

Apply conservation to the lab currents themselves. The caloric law and
frozen-in field per baryon are held fixed. Baryon balance and the normal
momentum equation determine the evolution. Energy and induction are
then consequences, even for a fluid instantaneously at rest.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)

/-- A real field on the time-space plane. -/
abbrev Profile := ℝ → ℝ → ℝ

/-- First derivatives tested along all differentiable spacetime curves.
This includes the coordinate lines and the moving characteristics. -/
def Jet (f : Profile) (t x a b : ℝ) : Prop :=
  ∀ {u v : ℝ → ℝ} {s u' v' : ℝ}, u s = t → v s = x → HasDerivAt u u' s →
    HasDerivAt v v' s → HasDerivAt (fun r => f (u r) (v r)) (a*u' + b*v') s

variable {t x a b c d : ℝ} {f g : Profile}

/-- Time derivative with spatial position fixed. -/
theorem Jet.time (h : Jet f t x a b) : HasDerivAt (fun r => f r x) a t := by
  simpa using h rfl rfl (hasDerivAt_id' t) (hasDerivAt_const t x)

/-- Space derivative with time fixed. -/
theorem Jet.space (h : Jet f t x a b) : HasDerivAt (f t) b x := by
  simpa using h rfl rfl (hasDerivAt_const x t) (hasDerivAt_id' x)

/-- Nonvacuum profiles in the rapidity and density coordinates. -/
structure Flow where
  y : Profile
  q : Profile
  positive : ∀ t x, 0 < q t x

/-- The physical state at a spacetime event. -/
def Flow.atPoint (F : Flow) (L : Law) (t x : ℝ) :=
  state L (F.y t x) (F.q t x) (F.positive t x)

/-- Time derivative of density plus space derivative of flux. -/
def residual (J : ℝ → ℝ → Current) (t x : ℝ) :=
  _root_.deriv (fun r => (J r x).density) t + _root_.deriv (fun r => (J t r).flux) x

/-- All baryon, induction and total stress equations in the smooth
sector of the planar shock problem. -/
def Balance (L : Law) (F : Flow) (t x : ℝ) :=
  residual (fun u v => (F.atPoint L u v).baryons) t x = 0 ∧
  residual (fun u v => (F.atPoint L u v).induction) t x = 0 ∧
  ∀ j, residual (fun u v => (F.atPoint L u v).stressCurrent j) t x = 0

/-- Scaled baryon divergence in the comoving frame. Arguments after q
are y_t, y_x, q_t and q_x. -/
def massEq (y q a b c d : ℝ) :=
  2 * cosh q * (cosh y * c + sinh y * d) + sinh q * (sinh y * a + cosh y * b)

/-- Scaled Euler equation in the normal direction. -/
def forceEq (y q a b c d : ℝ) :=
  cosh q * (cosh y * a + sinh y * b) + 2 * sinh q * (sinh y * c + cosh y * d)

variable {F : Flow} (L : Law)

private theorem rates {y q : ℝ → ℝ} (hy : HasDerivAt y a t) (hq : HasDerivAt q c t) :
    let s := sinh (q t)
    let z := cosh (q t)
    let u := sinh (y t)
    let w := cosh (y t)
    let W := scale L * s^2 * z^2
    let D := 2 * scale L * s * z * (z^2 + s^2) * c
    let P := 2 * scale L * s^3 * z * c
    HasDerivAt (fun r => energy L (y r) (q r)) (D*w^2 + 2*W*w*u*a - P) t ∧
    HasDerivAt (fun r => momentum L (y r) (q r)) (D*w*u + W*(w^2+u^2)*a) t ∧
    HasDerivAt (fun r => normal L (y r) (q r)) (D*u^2 + 2*W*w*u*a + P) t := by
  have hn := (hq.sinh.fun_pow 2).const_mul (scale L)
  have hP := (hn.fun_mul (hq.sinh.fun_pow 2)).div_const 2
  have hw := hn.fun_mul (hq.cosh.fun_pow 2)
  refine ⟨?_, ?_, ?_⟩
  · convert (hw.fun_mul (hy.cosh.fun_pow 2)).fun_sub hP using 1
    · rfl
    norm_num
    ring
  · convert (hw.fun_mul hy.cosh).fun_mul hy.sinh using 1
    · rfl
    norm_num
    ring
  · convert (hw.fun_mul (hy.sinh.fun_pow 2)).fun_add hP using 1
    · rfl
    norm_num
    ring

private theorem mass (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    residual (fun u v => (F.atPoint L u v).baryons) t x =
      scale L * sinh (F.q t x) * massEq (F.y t x) (F.q t x) a b c d := by
  have ht := ((hq.time.sinh.fun_pow 2).const_mul (scale L)).fun_mul hy.time.cosh
  have hx := ((hq.space.sinh.fun_pow 2).const_mul (scale L)).fun_mul hy.space.sinh
  exact (congrArg₂ (· + ·) ht.deriv hx.deriv).trans (by unfold massEq; norm_num; ring)

private theorem induction (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    residual (fun u v => (F.atPoint L u v).induction) t x =
      L.k * residual (fun u v => (F.atPoint L u v).baryons) t x := by
  have ht := hy.time.cosh.fun_mul
    (((hq.time.sinh.fun_pow 2).const_mul (scale L)).const_mul L.k)
  have hx := hy.space.sinh.fun_mul
    (((hq.space.sinh.fun_pow 2).const_mul (scale L)).const_mul L.k)
  rw [mass L hy hq]
  unfold residual
  simp [Flow.atPoint, state, State.induction, State.twoForm, density]
  rw [ht.deriv, hx.deriv]
  unfold massEq
  norm_num
  ring

/-- The two nontrivial stress divergences obtained by direct differentiation.
These are lab energy and momentum equations before imposing baryon balance. -/
theorem stress_residual (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) (j : Idx) :
    let y := F.y t x
    let q := F.q t x
    let M := scale L * sinh q * cosh q ^ 2 * massEq y q a b c d
    let P := scale L * sinh q ^ 2 * cosh q * forceEq y q a b c d
    residual (fun u v => (F.atPoint L u v).stressCurrent j) t x =
      if j = T₀ then -(cosh y * M + sinh y * P)
      else if j = X₁ then sinh y * M + cosh y * P else 0 := by
  obtain ⟨ht, ht', _⟩ := rates L hy.time hq.time
  obtain ⟨_, hx, hx'⟩ := rates L hy.space hq.space
  simp only [residual, Flow.atPoint, stress_eq]
  split_ifs
  · refine (congrArg₂ (· + ·) ht.neg.deriv hx.neg.deriv).trans ?_
    unfold massEq forceEq
    linear_combination -2 * scale L * c * sinh (F.q t x)^3 * cosh (F.q t x) *
      cosh_sq_sub_sinh_sq (F.y t x)
  · rw [ht'.deriv, hx'.deriv]
    unfold massEq forceEq
    linear_combination -2 * scale L * d * sinh (F.q t x)^3 * cosh (F.q t x) *
      cosh_sq_sub_sinh_sq (F.y t x)
  · simp

/-- Equivalence between the six physical current equations and the two
primitive evolution equations. No flux or propagation speed is divided out. -/
theorem balance_iff (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    Balance L F t x ↔ massEq (F.y t x) (F.q t x) a b c d = 0 ∧
      forceEq (F.y t x) (F.q t x) a b c d = 0 := by
  have hp := (scale_pos L).ne'
  have hs := (sinh_pos_iff.mpr (F.positive t x)).ne'
  have hc := (cosh_pos (F.q t x)).ne'
  have hw := (cosh_pos (F.y t x)).ne'
  simp only [Balance, induction L hy hq, mass L hy hq, stress_residual L hy hq]
  constructor
  · rintro ⟨h, _, hJ⟩
    simp [hp, hs] at h
    exact ⟨h, by simpa [hp, hs, hc, hw, h] using hJ X₁⟩
  · rintro ⟨h, h'⟩
    simp [h, h']


end PhyslibElectromagnetism.Curved.Fast
