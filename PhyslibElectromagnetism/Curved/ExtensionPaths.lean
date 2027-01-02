/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtensionAtlas
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paths through the rotating extension

In each chart a straight contraction of U and V keeps the radius between
the initial radius and the horizon. We bend the path off the equator in
the interior if necessary, avoiding the ring even for negative initial
radius. The two signs of the exponential link successive copies.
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

open Set Topology

variable {I : Set ℝ} {k : ℝ}

private def arc (x : SpaceTime 3) (t : ℝ) :=
  principal (t*x V₀) (if x Z₂ = 0 then t*(1-t) else t*x Z₂) (t*x P₃) (t*x U₁)

private theorem arc_start (x : SpaceTime 3) : arc x 0 = 0 := by
  apply (Lorentz.Vector.equivPi 3).injective
  funext i
  change arc x 0 i = (0 : SpaceTime 3) i
  fin_cases i <;> simp [arc, principal]

private theorem arc_end (x : SpaceTime 3) : arc x 1 = x := by
  apply (Lorentz.Vector.equivPi 3).injective
  funext i
  change arc x 1 i = x i
  by_cases hz : x Z₂ = 0 <;> fin_cases i <;> simp [arc, principal, hz]

private theorem arc_cont (x : SpaceTime 3) : Continuous (arc x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuous_coords
  intro i
  by_cases hz : x Z₂ = 0 <;> fin_cases i <;> simp [arc, principal, hz] <;> fun_prop

private theorem arc_in (hh : 0 < h) (ha : a ≠ 0) (hi : h ∈ I) (hc : Convex ℝ I)
    (hx : x ∈ domain a h I) (t : unitInterval) : arc x t ∈ domain a h I := by
  obtain ⟨hr, hv, hl, hu⟩ := hx
  obtain ⟨h₀, h₁⟩ := t.property
  obtain hzero | ht := h₀.eq_or_lt
  · rw [← hzero, arc_start]
    exact ⟨by simpa [radius, offset] using hi, at_origin a hh, by simp⟩
  obtain hone | hs := h₁.eq_or_lt
  · rw [hone, arc_end]
    exact ⟨hr,hv,hl,hu⟩
  have hz : arc x t Z₂ ∈ Ioo (-1 : ℝ) 1 ∧ arc x t Z₂ ≠ 0 := by
    simp only [arc, principal]
    simp
    split_ifs with he
    · exact ⟨⟨by nlinarith, by nlinarith [sq_nonneg (t.val)]⟩,
        mul_ne_zero ht.ne' (sub_pos.mpr hs).ne'⟩
    · exact ⟨⟨by nlinarith, by nlinarith⟩, mul_ne_zero ht.ne' he⟩
  refine ⟨?_, ⟨?_, ?_⟩, hz.1⟩
  · rw [show radius h (arc x t) = (1-t.val^2) • h + t.val^2 • radius h x by
      simp [radius, offset, arc, principal]; ring]
    exact hc hi hr (by nlinarith) (sq_nonneg _) (by ring)
  · have hn := hz.2
    unfold scale sigma
    positivity
  · nlinarith [mul_pos (sub_pos.mpr hz.1.2) (sub_pos.mpr hz.1.1)]

/-- Each integer level of a rotating chart is path connected through
its bifurcation surface, including the negative-radius sheet. -/
theorem to_level (hh : 0 < h) (ha : a ≠ 0) (hi : h ∈ I) (hc : Convex ℝ I)
    (y : Region a h I) :
    Joined (⟨(y.val.1, 0), by simpa [radius, offset] using hi, at_origin a hh, by simp⟩ :
      Region a h I) y := by
  refine ⟨⟨⟨fun t => ⟨(y.val.1, arc y.val.2 t), arc_in hh ha hi hc y.property t⟩,
    (continuous_const.prodMk ((arc_cont _).comp continuous_subtype_val)).subtype_mk _⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · exact Prod.ext rfl (arc_start _)
  · exact Prod.ext rfl (arc_end _)

namespace Pair

variable (p : Pair M a Q h k)

/-- The corresponding point at the inner bifurcation. -/
def innerVertex (n : ℤ) : p.Extension :=
  Weld.right p.join.transition ⟨(n,0), by simpa [radius, offset] using p.ordered,
    at_origin _ p.positive, by simp⟩

/-- A path through either component of the common strip. -/
theorem across (ha : a ≠ 0) (n : ℤ) (b : Bool) :
    Joined (p.vertex n) (p.innerVertex (n + if b then 0 else 1)) := by
  let y := principal 0 0 0 ((h+k)/2)
  have hl : k < y U₁ := by simp [y, principal]; linarith [p.ordered]
  have hu : y U₁ < h := by simp [y, principal]; linarith [p.ordered]
  have hy : Ingoing.regular a y :=
    (principal_domain _ _ _ _ _ (by norm_num)).mpr (Or.inl (by linarith [p.positive, p.ordered]))
  have hz : y Z₂ ∈ Ioo (-1 : ℝ) 1 := by simp [y, principal]
  have L := (to_level (p.positive.trans p.ordered) ha p.ordered (convex_Ioi k)
    (outerEvent (M := M) n b y hy hz hl)).map p.outer_open.continuous
  have R := (to_level p.positive ha p.ordered (convex_Iio h)
    (innerEvent (M := M) (n + if b then 0 else 1) b y hy hz hu)).map p.inner_open.continuous
  refine L.trans ?_
  rw [(p.level_rule n (n + if b then 0 else 1) b hy hz hl hu).mpr rfl]
  exact R.symm

/-- Successive outer copies are joined through their shared inner copy. -/
theorem step (ha : a ≠ 0) (n : ℤ) : Joined (p.vertex n) (p.vertex (n+1)) := by
  have R : Joined (p.vertex (n+1)) (p.innerVertex (n+1)) := by simpa using p.across ha (n+1) true
  exact (p.across ha n false).trans R.symm

/-- One path component contains all levels and both types of horizon. -/
theorem connected (ha : a ≠ 0) : PathConnectedSpace p.Extension := by
  have hv : ∀ n : ℤ, Joined (p.vertex 0) (p.vertex n) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact Joined.refl _
    | succ i ih => exact ih.trans (p.step ha _)
    | pred i ih =>
      have hs := p.step ha (-↑i-1)
      rw [sub_add_cancel] at hs
      exact ih.trans hs.symm
  have hc : ∀ z : p.Extension, Joined (p.vertex 0) z := by
    intro z
    rcases Weld.cover p.join.transition z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (hv x.val.1).trans ((to_level (p.positive.trans p.ordered) ha p.ordered
        (convex_Ioi k) x).map p.outer_open.continuous)
    · have hs : Joined (p.vertex y.val.1) (p.innerVertex y.val.1) := by
        simpa using p.across ha y.val.1 true
      exact ((hv _).trans hs).trans ((to_level p.positive ha p.ordered
        (convex_Iio h) y).map p.inner_open.continuous)
  exact ⟨⟨p.vertex 0⟩, fun x y => (hc x).symm.trans (hc y)⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
