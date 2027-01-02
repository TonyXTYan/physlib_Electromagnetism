/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtremeSphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The alternating extension of extremal Kerr–Newman

The extremal horizon has no bifurcation sphere in these charts. Glue
an integer family of advanced charts to a second family of reversed
retarded charts over the two open components r ≠ M. A common continuous
separator keeps the two sets of horizon points distinct, even though
their radii coincide.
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

open Set Filter Topology

namespace Extremal
open Real

open Spherical TopologicalSpace

/-- An entire family of regular advanced or reversed retarded blocks. -/
abbrev Pieces (a : ℝ) :=
  {z : ℤ × Block // sigma a z.2.1.2 (z.2.2.val 2) ≠ 0}

/-- The two overlap components. -/
def away (M a : ℝ) : Set (Pieces a) := {x | x.val.2.1.2 ≠ M}

/-- Radius is continuous on both families. -/
theorem continuous_r (a : ℝ) : Continuous (fun x : Pieces a => x.val.2.1.2) :=
  continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- Entire open gluing domain. -/
theorem open_away (M a : ℝ) : IsOpen (away M a) :=
  isOpen_ne_fun (continuous_r a) continuous_const

/-- Move up one level on the r < M side, staying at the same
level on the r > M side. The inverse has step −1. -/
def change (M : ℝ) (step : ℤ) (x : Pieces a) : Pieces a :=
  ⟨(x.val.1 + if x.val.2.1.2 < M then step else 0, swap M a x.val.2), x.property⟩

/-- Undo the level shift and the change of coordinates. -/
theorem back (M : ℝ) (step : ℤ) (x : Pieces a) :
    change M (-step) (change M step x) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ (swap_twice M a x.val.2)
  change x.val.1 + (if x.val.2.1.2 < M then step else 0) +
    (if x.val.2.1.2 < M then -step else 0) = x.val.1
  split <;> simp

/-- The level changes by a locally constant integer off the horizon. -/
theorem change_cont (M a : ℝ) (step : ℤ) :
    ContinuousOn (change (a := a) M step) (away M a) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_subtype_rng]
  have hx' : x.val.2.1.2 ≠ M := hx
  have hc : ContinuousAt (fun y : Pieces a =>
      (y.val.1 + if x.val.2.1.2 < M then step else 0, swap M a y.val.2)) x :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt.add continuousAt_const).prodMk_nhds
      ((swap_cont a (z := x.val.2) hx').comp (f := fun y : Pieces a => y.val.2)
        (continuous_snd.comp continuous_subtype_val).continuousAt)
  refine hc.tendsto.congr' ?_
  rcases lt_or_gt_of_ne hx' with hl | hl
  · filter_upwards [(continuous_r a).continuousAt.eventually (gt_mem_nhds hl)] with y hy
    simp [change,hl,hy]
  · filter_upwards [(continuous_r a).continuousAt.eventually (lt_mem_nhds hl)] with y hy
    simp [change,not_lt.mpr hl.le,not_lt.mpr hy.le]

/-- The two open overlaps are identified by inverse homeomorphisms. -/
def transition (M a : ℝ) : OpenPartialHomeomorph (Pieces a) (Pieces a) where
  toFun := change M 1
  invFun := change M (-1)
  source := away M a
  target := away M a
  map_source' _ hx := hx
  map_target' _ hx := hx
  left_inv' x _ := back M 1 x
  right_inv' x _ := by simpa using back M (-1) x
  open_source := open_away M a
  open_target := open_away M a
  continuousOn_toFun := change_cont M a 1
  continuousOn_invFun := change_cont M a (-1)

/-- Spherical tower for the double root. Interpreted as an electrovac
extension when M² = a² + Q². -/
abbrev Tower (M a : ℝ) := Weld.Space (transition M a)

/-- No doubled horizon points. The rescaled time has opposite
limiting values on the two families at a degenerate horizon. -/
theorem hausdorff (hm : 0 < M) (a : ℝ) : T2Space (Tower M a) := by
  let f := fun x : Pieces a => separator M a x.val.2.1.1 x.val.2.1.2
  have hc : Continuous f := (separator_cont M a).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  apply Weld.hausdorff (transition M a) hc hc.neg
  · intro x hx
    exact separator_flip a _ (show x.val.2.1.2 ≠ M from hx)
  · intro x hx y hy
    have hr : x.val.2.1.2 = M := not_not.mp hx
    have hs : y.val.2.1.2 = M := not_not.mp hy
    simp [f, separator, hr, hs]
    nlinarith [sq_nonneg a]

/-- Countable base despite the infinite repetition of horizons. -/
theorem countable (M a : ℝ) : SecondCountableTopology (Tower M a) := by
  apply TopologicalSpace.Quotient.secondCountableTopology
  exact isOpenMap_sum.mpr ⟨(Weld.left_open _).isOpenMap, (Weld.right_open _).isOpenMap⟩

/-- The complete set of identifications, including the level. -/
theorem same_event (M : ℝ) (x y : Pieces a) :
    Weld.left (transition M a) x = Weld.right (transition M a) y ↔
      x.val.2.1.2 ≠ M ∧ change M 1 x = y := Weld.overlap _ _ _

/-- Every advanced horizon contains ℝ × S² and there is one on
each level. No quotient by translations along the generators. -/
def horizon (hm : 0 < M) (a : ℝ) (z : ℤ × ℝ × Sky) : Pieces a :=
  ⟨(z.1,(z.2.1,M),z.2.2), by change M^2+a^2*(z.2.2.val 2)^2 ≠ 0; positivity⟩

/-- The generators and the levels remain distinct in the extension. -/
theorem horizons (hm : 0 < M) (a : ℝ) :
    Function.Injective (Weld.left (transition M a) ∘ horizon hm a) := by
  intro z w h
  exact congrArg (fun x : Pieces a => (x.val.1,x.val.2.1.1,x.val.2.2))
    (Weld.left_injective _ h)

/-- Opposite horizon branches are disjoint at extremality. -/
theorem disjoint (hm : 0 < M) (a : ℝ) (z w : ℤ × ℝ × Sky) :
    Weld.left (transition M a) (horizon hm a z) ≠
    Weld.right (transition M a) (horizon hm a w) :=
  fun h => ((same_event _ _ _).mp h).1 rfl

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
