/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Spherical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kerr–Newman tower with physical angular spheres

Both spherical families contain full copies of the horizon branches
including their axes. The intermediate regions are glued using the
rotations of Spherical and the same integer rule as the open cover.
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

open Set TopologicalSpace Topology Filter Spherical
variable {I J : Set ℝ} {k : ℝ}

/-- Regular spherical blocks excluding just the ring and radii outside the interval. -/
abbrev Shell (a h : ℝ) (I : Set ℝ) :=
  {x : ℤ × Block // radius h (read x.2) ∈ I ∧ scale a h (read x.2) ≠ 0}

/-- Read the radial coordinates from a spherical family. -/
def base (p : Shell a h I) := read p.val.2

/-- The base projection is continuous even at the poles. -/
theorem base_cont (a h : ℝ) (I : Set ℝ) : Continuous (base (a := a) (h := h) (I := I)) :=
  read_cont.comp (continuous_snd.comp continuous_subtype_val)

/-- Each angular direction gives a bifurcation point. -/
def bifurcate (a : ℝ) (hr : 0 < h) (hi : h ∈ I) (n : ℤ) (w : Sky) : Shell a h I :=
  ⟨(n, (0,0), w), by simpa [radius, offset, Spherical.read, principal] using hi, by
    simp [scale, sigma, radius, offset, Spherical.read, principal]
    positivity⟩

namespace Join

variable (e : Join M a Q h k I J)

/-- The domain of the spherical overlap. -/
def belt (_ : Join M a Q h k I J) : Set (Shell a h I) :=
  {p | radius h (base p) ∈ J}

/-- The overlap is open, without an angle restriction. -/
theorem belt_open : IsOpen e.belt :=
  e.hj.preimage ((radius_continuous h).comp (base_cont a h I))

/-- The logarithm is regular on the overlap. -/
theorem away {p : Shell a h I} (hp : p ∈ e.belt) : base p V₀ ≠ 0 := by
  intro hz
  have hr : radius h (base p) ∈ J := hp
  rw [show radius h (base p) = h by simp [radius, offset, hz]] at hr
  exact e.jh hr

/-- Spherical change of root. Outside the common domain use the
target's bifurcation sphere as the unused default. -/
def shift (p : Shell a h I) : Shell a k J := by
  classical
  by_cases hp : p ∈ e.belt
  · exact ⟨(p.val.1 + if side (base p) then 0 else e.step, move M a h k p.val.2),
      by simpa only [radius_move] using (show radius h (read p.val.2) ∈ J from hp),
      by simpa only [scale, radius_move, latitude_move] using p.property.2⟩
  · exact bifurcate a e.kp e.jk 0 p.val.2.2

/-- Exact level and spherical coordinates of the image. -/
theorem shift_eq {p : Shell a h I} (hp : p ∈ e.belt) :
    (e.shift p).val = (p.val.1 + if side (base p) then 0 else e.step, move M a h k p.val.2) := by
  simp [shift, hp]

/-- Both descriptions of a physical event use the same radius. -/
theorem radial {p : Shell a h I} (hp : p ∈ e.belt) :
    radius k (base (e.shift p)) = radius h (base p) := by
  simp only [base, e.shift_eq hp, radius_move]

/-- Image of the overlap. -/
theorem inside {p : Shell a h I} (hp : p ∈ e.belt) : e.shift p ∈ e.rev.belt := by
  change radius k (base (e.shift p)) ∈ I
  rw [e.radial hp]
  exact p.property.1

/-- Reversing both the rotation and level shift. -/
theorem inverse {p : Shell a h I} (hp : p ∈ e.belt) : e.rev.shift (e.shift p) = p := by
  apply Subtype.ext
  rw [e.rev.shift_eq (e.inside hp)]
  unfold base
  rw [e.shift_eq hp]
  simp only [side_move, reversible e.first e.second _ (e.away hp), rev, base]
  refine Prod.ext ?_ rfl
  change p.val.1 + (if side (base p) then 0 else e.step) +
    (if side (base p) then 0 else -e.step) = p.val.1
  split <;> simp

/-- Continuity of the gluing, with the level shift locally constant. -/
theorem shift_cont : ContinuousOn e.shift e.belt := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_subtype_rng]
  have hc : ContinuousAt (fun z : Shell a h I =>
      (z.val.1 + if side (base p) then 0 else e.step, move M a h k z.val.2)) p :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt.add continuousAt_const).prodMk_nhds
      ((move_cont M a h k (z := p.val.2) (e.away hp)).comp
        (f := fun z : Shell a h I => z.val.2) (continuous_snd.comp continuous_subtype_val).continuousAt)
  rw [e.shift_eq hp]
  refine hc.tendsto.congr' ?_
  filter_upwards [e.belt_open.mem_nhds hp,
    (base_cont a h I).continuousAt (side_near (e.away hp))] with z hz hs
  change side (base z) = side (base p) at hs
  rw [e.shift_eq hz, hs]

/-- The physical gluing map for the charged rotating spacetime. -/
def physical : OpenPartialHomeomorph (Shell a h I) (Shell a k J) where
  toFun := e.shift
  invFun := e.rev.shift
  source := e.belt
  target := e.rev.belt
  map_source' _ := e.inside
  map_target' _ := e.rev.inside
  left_inv' _ := e.inverse
  right_inv' p hp := by
    have hi := e.rev.inverse hp
    rw [show e.rev.rev = e by simp [rev]] at hi
    exact hi
  open_source := e.belt_open
  open_target := e.rev.belt_open
  continuousOn_toFun := e.shift_cont
  continuousOn_invFun := e.rev.shift_cont

end Join

namespace Pair

variable (p : Pair M a Q h k)

/-- Spherical Kerr–Newman extension through the alternating simple roots. -/
abbrev Spacetime := Weld.Space p.join.physical

/-- The spherical extension is Hausdorff. -/
theorem hausdorff : T2Space p.Spacetime := by
  apply Weld.hausdorff p.join.physical
    ((radius_continuous h).comp (base_cont a h (Ioi k)))
    ((radius_continuous k).comp (base_cont a k (Iio h)))
  · intro x hx
    exact p.join.radial hx
  · intro x hx y hy
    exact lt_of_le_of_lt (le_of_not_gt (show ¬k < radius k (base y) from hy))
      (p.ordered.trans_le (le_of_not_gt (show ¬radius h (base x) < h from hx)))

/-- There is a countable basis for the topology of the whole extension. -/
theorem countable : SecondCountableTopology p.Spacetime := by
  apply TopologicalSpace.Quotient.secondCountableTopology
  exact isOpenMap_sum.mpr ⟨(Weld.left_open _).isOpenMap, (Weld.right_open _).isOpenMap⟩

/-- An entire sphere at every outer bifurcation. -/
def spheres (z : ℤ × Sky) : p.Spacetime :=
  Weld.left p.join.physical (bifurcate a (p.positive.trans p.ordered) p.ordered z.1 z.2)

/-- Neither the separate copies nor any of the angular directions
within one sphere are identified at the bifurcation. -/
theorem distinct : Function.Injective p.spheres := by
  intro x y e
  exact congrArg (fun z : Shell a h (Ioi k) => (z.val.1, z.val.2.2))
    (Weld.left_injective _ e)

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
