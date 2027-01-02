/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonStrip
public import PhyslibElectromagnetism.Curved.Weld
public import PhyslibElectromagnetism.Curved.RingSingularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The alternating Kerr–Newman extension

At every integer level use an outer bifurcation chart on r > r₋
and an inner bifurcation chart on r < r₊. The disjoint middle strips
are paired at the same and the next level respectively. We construct
the actual topological quotient, prove it Hausdorff and show that
there is a new bifurcation surface at every level. This construction
uses unwrapped azimuth and excludes the axes and the curvature ring.
The inner chart includes negative radii.

This is an explicit extension through all the simple horizons. The
Hausdorff and continuation results here do not assert that every
isometric embedding into a larger spacetime is surjective.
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
variable {k : ℝ}

/-- A pair of distinct positive horizon radii, larger first. -/
structure Pair (M a Q h k : ℝ) : Prop where
  outer : Simple M a Q h
  inner : Simple M a Q k
  ordered : k < h
  positive : 0 < k

/-- All positive-mass strictly subextremal black holes with nonzero
charge or spin yield a pair of positive simple roots. -/
theorem subextremal (hm : 0 < M) (hs : a^2+Q^2 < M^2) (hp : 0 < a^2+Q^2) :
    Pair M a Q (M+Real.sqrt (M^2-(a^2+Q^2))) (M-Real.sqrt (M^2-(a^2+Q^2))) := by
  have hd := Real.sqrt_pos_of_pos (sub_pos.mpr hs)
  have hl : 0 < M - Real.sqrt (M^2-(a^2+Q^2)) := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs.le)]
  refine ⟨⟨(Ingoing.roots hs.le).mpr (Or.inl rfl), by linarith, by positivity⟩,
    ⟨(Ingoing.roots hs.le).mpr (Or.inr rfl), by linarith, by positivity⟩, by linarith, hl⟩

/-- The radii 4 and 2 used in the charged rotating horizon check. -/
theorem rotating_pair : Pair 3 2 2 4 2 :=
  ⟨⟨by norm_num [delta], by norm_num, by norm_num⟩,
    ⟨by norm_num [delta], by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

namespace Pair

variable (p : Pair M a Q h k)

/-- Adjacent blocks meet along precisely k < r < h, with opposite
signs of V giving different neighbours. -/
def join : Join M a Q h k (Ioi k) (Iio h) :=
  ⟨p.outer, p.inner, p.ordered, p.ordered, lt_irrefl h, lt_irrefl k, isOpen_Ioi, isOpen_Iio,
    p.positive.trans p.ordered, p.positive, 1⟩

/-- The countable union with its overlaps identified and quotient topology. -/
abbrev Extension := Weld.Space p.join.transition

/-- The entire family of outer charts embeds openly. -/
theorem outer_open : IsOpenEmbedding (Weld.left p.join.transition) := Weld.left_open _

/-- The entire family of inner charts embeds openly. -/
theorem inner_open : IsOpenEmbedding (Weld.right p.join.transition) := Weld.right_open _

/-- Opposite ends cannot be doubled by gluing. Points outside the
common strips on opposite sides are separated by the radius. -/
theorem separated : T2Space p.Extension := by
  apply Weld.hausdorff p.join.transition
    (r := fun x => radius h x.val.2) (s := fun x => radius k x.val.2)
    ((radius_continuous h).comp (continuous_snd.comp continuous_subtype_val))
    ((radius_continuous k).comp (continuous_snd.comp continuous_subtype_val))
  · intro x hx
    change radius k (p.join.forward x).val.2 = _
    rw [p.join.forward_val x hx, radius_change]
  · intro x hx y hy
    change ¬ radius h x.val.2 < h at hx
    change ¬ k < radius k y.val.2 at hy
    exact lt_of_le_of_lt (le_of_not_gt hy) (p.ordered.trans_le (le_of_not_gt hx))

/-- Characterisation of cross-chart equality, with no implicit
identification of levels at either horizon. -/
theorem same_event (x : Region a h (Ioi k)) (y : Region a k (Iio h)) :
    Weld.left p.join.transition x = Weld.right p.join.transition y ↔
      radius h x.val.2 < h ∧
      y.val = (x.val.1 + if side x.val.2 then 0 else 1, changeRoot M a h k x.val.2) := by
  rw [Weld.overlap]
  change x ∈ p.join.strip ∧ p.join.forward x = y ↔ _
  refine and_congr_right (a := x ∈ p.join.strip) fun hx => ?_
  rw [Subtype.ext_iff, p.join.forward_val x hx, eq_comm]
  rfl

/-- Chosen equatorial point on each outer bifurcation sphere. -/
def vertex (n : ℤ) : p.Extension :=
  Weld.left p.join.transition ⟨(n,0), by simpa [radius, offset] using p.ordered,
    at_origin _ (p.positive.trans p.ordered), by simp⟩

/-- The extension has infinitely many distinct bifurcation points,
even at fixed radius, latitude and azimuth. -/
theorem infinitely_many : Function.Injective p.vertex := by
  intro n m he
  have eq := Weld.left_injective p.join.transition he
  exact congrArg (fun x : Region a h (Ioi k) => x.val.1) eq

/-- Embed an advanced event on a specified level of the outer family. -/
def outerEvent (M : ℝ) (n : ℤ) (b : Bool) (y : SpaceTime 3)
    (hy : Ingoing.regular a y) (hz : y Z₂ ∈ Ioo (-1 : ℝ) 1) (hr : k < y U₁) :
    Region a h (Ioi k) :=
  ⟨(n, embed M a h b y), by simpa only [mem_Ioi, radius_embed] using hr,
    by simpa [valid, scale, embed, radius, offset, div_mul_cancel₀ _ (signed_ne _ _),
      Ingoing.regular, weight] using hy, by simpa [embed] using hz⟩

/-- The same advanced coordinates embedded in an inner family. -/
def innerEvent (M : ℝ) (n : ℤ) (b : Bool) (y : SpaceTime 3)
    (hy : Ingoing.regular a y) (hz : y Z₂ ∈ Ioo (-1 : ℝ) 1) (hr : y U₁ < h) :
    Region a k (Iio h) :=
  ⟨(n, embed M a k b y), by simpa only [mem_Iio, radius_embed] using hr,
    by simpa [valid, scale, embed, radius, offset, div_mul_cancel₀ _ (signed_ne _ _),
      Ingoing.regular, weight] using hy, by simpa [embed] using hz⟩

/-- At fixed advanced coordinates in the strip, the sign of V exactly
determines whether the level stays the same or increases by one. -/
theorem level_rule (n m : ℤ) (b : Bool) {y : SpaceTime 3}
    (hy : Ingoing.regular a y) (hz : y Z₂ ∈ Ioo (-1 : ℝ) 1)
    (hl : k < y U₁) (hu : y U₁ < h) :
    Weld.left p.join.transition (outerEvent (M := M) n b y hy hz hl) =
      Weld.right p.join.transition (innerEvent (M := M) m b y hy hz hu) ↔
      m = n + if b then 0 else 1 := by
  rw [same_event p]
  simp only [outerEvent, innerEvent, radius_embed, hu, side_embed, changeRoot,
    advanced_embed p.outer, Prod.mk.injEq, and_true, true_and]

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
