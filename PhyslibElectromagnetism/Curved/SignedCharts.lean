/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Bifurcation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two signed copies of advanced Kerr–Newman

On each half V ≠ 0 the transition and inverse use ordinary real
logarithms and exponentials. Both copies meet the new V = 0 branch.
These inverses also give transition maps between inner and outer
bifurcation charts via the same advanced coordinates.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

/-- Exponential with a choice of sign. -/
def signedExp (b : Bool) (s : ℝ) := if b then Real.exp s else -Real.exp s

/-- Sign of the advanced half of the chart. -/
def side (x : SpaceTime 3) : Bool := decide (0 < x V₀)

/-- The logarithm recovers the parameter on either copy. -/
@[simp] theorem log_signedExp (b : Bool) (s : ℝ) :
    Real.log (signedExp b s) = s := by
  cases b <;> simp [signedExp, Real.log_neg_eq_log]

/-- Neither exponential can reach V = 0. -/
theorem signed_ne (b : Bool) (s : ℝ) : signedExp b s ≠ 0 := by
  cases b <;> simp [signedExp, (Real.exp_pos s).ne']

/-- Nonzero V is recovered using its sign. -/
theorem signed_log (hv : x V₀ ≠ 0) :
    signedExp (side x) (Real.log (x V₀)) = x V₀ := by
  simp only [signedExp, side, decide_eq_true_eq, Real.exp_log_eq_abs hv]
  split
  · exact abs_of_pos ‹_›
  · rw [abs_of_nonpos (le_of_not_gt ‹_›), neg_neg]

/-- Recover advanced coordinates from a half of a bifurcation chart. -/
def advanced (M a h : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  ⟨fun i => if i = V₀ then (h^2+a^2)/(h-M)*Real.log (x V₀)
    else if i = U₁ then radius h x else if i = Z₂ then x Z₂
    else x P₃ + a/(h-M)*Real.log (x V₀)⟩

/-- Embed an advanced chart in the chosen signed half of the extension. -/
def embed (M a h : ℝ) (b : Bool) (y : SpaceTime 3) : SpaceTime 3 :=
  let V := signedExp b ((h-M)/(h^2+a^2)*y V₀)
  ⟨fun i => if i = V₀ then V else if i = U₁ then (y U₁-h)/V else if i = Z₂ then y Z₂
    else y P₃ - a/(h^2+a^2)*y V₀⟩

/-- The two embeddings have disjoint images. -/
@[simp] theorem side_embed (M a h : ℝ) (b : Bool) (y : SpaceTime 3) :
    side (embed M a h b y) = b := by
  cases b <;> simp [side, embed, signedExp, Real.exp_pos, (Real.exp_pos _).le]

/-- Neither image meets the omitted branch of the advanced system. -/
theorem embed_ne (M a h : ℝ) (b : Bool) (y : SpaceTime 3) :
    embed M a h b y V₀ ≠ 0 := signed_ne _ _

/-- Embedding preserves the physical radius. -/
@[simp] theorem radius_embed (M a h : ℝ) (b : Bool) (y : SpaceTime 3) :
    radius h (embed M a h b y) = y U₁ := by
  simp [radius, offset, embed, div_mul_cancel₀ _ (signed_ne _ _)]

/-- The advanced domain condition is exactly the regularity of the new
radial and polar coordinates. -/
theorem regular_advanced (M : ℝ) (hx : valid a h x) :
    Ingoing.regular a (advanced M a h x) := by
  simpa [Ingoing.regular, weight, advanced, valid, scale] using hx

/-- Composition on the entire advanced chart, also on the horizons. -/
theorem advanced_embed (H : Simple M a Q h) (b : Bool) (y : SpaceTime 3) :
    advanced M a h (embed M a h b y) = y := by
  have hd := H.slope
  have hb := H.radius
  apply (Lorentz.Vector.equivPi 3).injective
  funext i
  fin_cases i <;> simp [advanced, embed, radius, offset, div_mul_cancel₀ _ (signed_ne _ _)] <;>
    field_simp
  ring

/-- Composition on either V half, with the sign determined by the point. -/
theorem embed_advanced (H : Simple M a Q h) (hv : x V₀ ≠ 0) :
    embed M a h (side x) (advanced M a h x) = x := by
  have hd := H.slope
  have hb := H.radius
  have he : (h-M)/(h^2+a^2)*((h^2+a^2)/(h-M)*Real.log (x V₀)) = Real.log (x V₀) := by
    field_simp
  apply (Lorentz.Vector.equivPi 3).injective
  funext i
  fin_cases i <;> simp [embed, advanced, he, signed_log hv, radius, offset] <;>
    field_simp
  ring

/-- On each half the logarithm in the real convention is analytic. -/
theorem log_analytic (hv : x V₀ ≠ 0) :
    AnalyticAt ℝ (fun z : SpaceTime 3 => Real.log (z V₀)) x := by
  have he : AnalyticAt ℝ (fun z : SpaceTime 3 => z V₀) x :=
    (Lorentz.Vector.coordCLM V₀).analyticAt x
  rcases lt_or_gt_of_ne hv with hn|hp
  · simpa only [Function.comp_def, Pi.neg_apply, Real.log_neg_eq_log] using
      (analyticAt_log (neg_pos.mpr hn)).comp (f := -(fun z : SpaceTime 3 => z V₀)) (x := x) he.neg
  · exact (analyticAt_log hp).comp (f := fun z : SpaceTime 3 => z V₀) (x := x) he

/-- Forward transition functions are real analytic wherever V ≠ 0. -/
theorem analytic_advanced (M a h : ℝ) (hv : x V₀ ≠ 0) (i : Idx) :
    AnalyticAt ℝ (fun z => advanced M a h z i) x := by
  have hc (j : Idx) : AnalyticAt ℝ (fun z : SpaceTime 3 => z j) x :=
    (Lorentz.Vector.coordCLM j).analyticAt x
  have hl := log_analytic hv
  have hu := hc U₁
  have hp := hc P₃
  have hv' := hc V₀
  have hz := hc Z₂
  fin_cases i <;> simp [advanced, radius, offset] <;> fun_prop

/-- Inverse transitions are analytic for every finite advanced time. -/
theorem analytic_embed (M a h : ℝ) (b : Bool) (y : SpaceTime 3) (i : Idx) :
    AnalyticAt ℝ (fun z => embed M a h b z i) y := by
  have hc (j : Idx) : AnalyticAt ℝ (fun z : SpaceTime 3 => z j) y :=
    (Lorentz.Vector.coordCLM j).analyticAt y
  have hu := hc U₁
  have hp := hc P₃
  have hv := hc V₀
  have hz := hc Z₂
  have he : AnalyticAt ℝ (fun z : SpaceTime 3 => signedExp b ((h-M)/(h^2+a^2)*z V₀)) y := by
    cases b <;> simp [signedExp] <;> fun_prop
  fin_cases i <;> simp [embed] <;> fun_prop (disch := exact signed_ne _ _)

/-- Assemble componentwise continuity into a spacetime-valued map. -/
theorem continuous_coords {E : Type*} [TopologicalSpace E] {f : E → SpaceTime 3} {p : E}
    (hf : ∀ i, ContinuousAt (fun y => f y i) p) : ContinuousAt f p := by
  have hs : ContinuousAt (fun y => Lorentz.Vector.equivPi 3 (f y)) p :=
    continuousAt_pi.mpr hf
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (Lorentz.Vector.equivPi 3).symm.continuous.continuousAt.comp hs

/-- Signed advanced time never needs a sign choice on one open half. -/
theorem side_near (hv : x V₀ ≠ 0) : ∀ᶠ z in 𝓝 x, side z = side x := by
  have hc := (differentiableAt_coord V₀ x).continuousAt
  rcases lt_or_gt_of_ne hv with hn|hp
  · filter_upwards [hc.eventually (gt_mem_nhds hn)] with z hz
    simp [side, not_lt.mpr hn.le, not_lt.mpr (show z V₀ < 0 from hz).le]
  · filter_upwards [hc.eventually (lt_mem_nhds hp)] with z hz
    simp [side, hp, show 0 < z V₀ from hz]

end PhyslibElectromagnetism.Curved.Kruskal
