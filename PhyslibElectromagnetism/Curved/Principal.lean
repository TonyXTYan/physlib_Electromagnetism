/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Projection
public import PhyslibElectromagnetism.Curved.Escape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global continuation of the ingoing principal congruence

Map the advanced solution with arbitrary real radius into the spherical
tower. Its two descriptions agree on an open overlap. For rotating
solutions the off-equatorial principal rays continue to all real values
of their affine parameter. For nonzero charge the equatorial rays have
no finite-curvature continuation through r = 0.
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

open Set Topology Filter
variable {k u : ℝ}

/-- Regular advanced events with unwrapped azimuth and no axis points. -/
abbrev Event (a : ℝ) :=
  {y : SpaceTime 3 // Ingoing.regular a y ∧ y Z₂ ∈ Ioo (-1 : ℝ) 1}

namespace Pair

variable (p : Pair M a Q h k) (n : ℤ) (b : Bool)

/-- Global insertion of an advanced chart in a signed pair of levels. -/
def lift (y : Event a) : p.Extension :=
  if hl : k < y.val U₁ then
    Weld.left p.join.transition (outerEvent (M := M) n b y.val y.property.1 y.property.2 hl)
  else
    Weld.right p.join.transition (innerEvent (M := M) (n + if b then 0 else 1) b y.val
      y.property.1 y.property.2 ((le_of_not_gt hl).trans_lt p.ordered))

/-- Outer representation above the inner horizon. -/
theorem lift_outer {y : Event a} (hl : k < y.val U₁) :
    p.lift n b y =
    Weld.left p.join.transition (outerEvent (M := M) n b y.val y.property.1 y.property.2 hl) := by
  rw [lift, dite_eq_left hl]

/-- Inner representation below the outer horizon, with the level
shift determined by the chosen sign. -/
theorem lift_inner {y : Event a} (hu : y.val U₁ < h) :
    p.lift n b y =
    Weld.right p.join.transition (innerEvent (M := M) (n + if b then 0 else 1) b y.val
      y.property.1 y.property.2 hu) := by
  by_cases hl : k < y.val U₁
  · rw [p.lift_outer n b hl]
    exact (p.level_rule _ _ _ _ _ _ _).mpr rfl
  · rw [lift, dite_eq_right hl]

private theorem ce (M a h : ℝ) (b : Bool) : Continuous (embed M a h b) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuous_coords fun i => (analytic_embed M a h b x i).continuousAt

/-- The advanced chart maps continuously through both roots. -/
theorem lift_cont : Continuous (p.lift n b) := by
  have cr : Continuous (fun y : Event a => y.val U₁) :=
    (Lorentz.Vector.coordCLM U₁).continuous.comp continuous_subtype_val
  let L := {y : Event a | k < y.val U₁}
  let R := {y : Event a | y.val U₁ < h}
  have hL : ContinuousOn (p.lift n b) L := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : L.domRestrict (p.lift n b) = fun y =>
        Weld.left p.join.transition (outerEvent (M := M) n b y.val.val y.val.property.1
          y.val.property.2 y.property) := funext fun y => p.lift_outer _ _ y.property
    rw [he]
    apply p.outer_open.continuous.comp
    exact (continuous_const.prodMk ((ce M a h b).comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  have hR : ContinuousOn (p.lift n b) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.domRestrict (p.lift n b) = fun y =>
        Weld.right p.join.transition (innerEvent (M := M) (n + if b then 0 else 1) b y.val.val
          y.val.property.1 y.val.property.2 y.property) := funext fun y => p.lift_inner _ _ y.property
    rw [he]
    apply p.inner_open.continuous.comp
    exact (continuous_const.prodMk ((ce M a k b).comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  have hcov : L ∪ R = univ := eq_univ_of_forall fun y =>
    (lt_or_ge k (y.val U₁)).imp_right fun hr => hr.trans_lt p.ordered
  rw [← continuousOn_univ, ← hcov]
  exact hL.union_of_isOpen hR (isOpen_lt continuous_const cr) (isOpen_lt cr continuous_const)

/-- The corresponding events on the physical angular sphere. -/
def insert (y : Event a) : p.Spacetime := p.project (p.lift n b y)

/-- Continuity includes the two horizon crossings on each level. -/
theorem insert_cont : Continuous (p.insert n b) := p.project_cont.comp (p.lift_cont n b)

/-- The curvature scalar on this image is the Ricci contraction of
the advanced Einstein–Maxwell solution. -/
theorem ricci_insert (y : Event a) :
    p.invariant (p.insert n b y) = ricciSquare (Ingoing.chart M a Q) y.val := by
  apply p.agreement _ y.property.1
  unfold insert
  rcases lt_or_ge k (y.val U₁) with hl | hu
  · rw [p.lift_outer n b hl]
    change scale a h (embed M a h b y.val) = weight a y.val
    rw [scale, radius_embed]
    rfl
  · rw [p.lift_inner n b (hu.trans_lt p.ordered)]
    change scale a k (embed M a k b y.val) = weight a y.val
    rw [scale, radius_embed]
    rfl

/-- A principal null ray at nonzero spin and non-equatorial latitude
has an image through both horizons for every real affine parameter.
Nullity and the geodesic equation use the actual advanced connection. -/
theorem through (ha : a ≠ 0) (hu : u ∈ Ioo (-1 : ℝ) 1) (he : u ≠ 0) (v φ : ℝ) :
    ∃ γ : ℝ → p.Spacetime, Continuous γ ∧ ∀ r : ℝ,
      p.invariant (γ r) = 4*Q^4/(r^2+a^2*u^2)^4 ∧
      (Ingoing.chart M a Q).gComp (principal v u φ r) U₁ U₁ = 0 ∧
      (∀ i, (Ingoing.chart M a Q).christoffel (principal v u φ r) i U₁ U₁ = 0) ∧
      (∀ i, HasDerivAt (fun s => principal v u φ s i) (if i = U₁ then (1 : ℝ) else 0) r) ∧
      ∃ y : Event a, y.val = principal v u φ r ∧ γ r = p.insert n b y := by
  have hs : 1-u^2 ≠ 0 := by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)]
  let f (r : ℝ) : Event a := ⟨principal v u φ r,
    (principal_domain _ _ _ _ _ hs).mpr (Or.inr ⟨ha, he⟩), hu⟩
  have hc : Continuous (principal v u φ) :=
    continuous_iff_continuousAt.mpr fun r => continuous_coords fun i =>
      (tangent v u φ r i).continuousAt
  refine ⟨p.insert n b ∘ f, (p.insert_cont n b).comp (hc.subtype_mk _), fun r => ?_⟩
  have hh := affine M Q (f r).property.1
  refine ⟨?_, hh.1, hh.2, tangent v u φ r, f r, rfl, rfl⟩
  rw [Function.comp_apply, ricci_insert, invariant_eq M Q (f r).property.1]
  rfl

/-- For nonzero charge no equatorial principal ray ending at the ring
can be assigned an endpoint with continuous finite Ricci invariant,
even in a further extension of the tower. -/
theorem obstruction {E : Type*} [TopologicalSpace E] (hq : Q ≠ 0)
    (v φ : ℝ) (γ : ℝ → p.Spacetime)
    (hr : ∀ r > 0, ∃ y : Event a, y.val = principal v 0 φ r ∧ γ r = p.insert n b y)
    (f : p.Spacetime → E) (R : E → ℝ) (hc : ∀ z, R (f z) = p.invariant z)
    {z : E} (hz : ContinuousAt R z) :
    ¬ Tendsto (fun r => f (γ r)) (𝓝[>] 0) (𝓝 z) := by
  intro he
  apply incomplete M a hq v φ (R z)
  refine (hz.tendsto.comp he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r h
  obtain ⟨y,hy,hg⟩ := hr r h
  simp only [Function.comp_def, hc, hg, ricci_insert, hy]

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
