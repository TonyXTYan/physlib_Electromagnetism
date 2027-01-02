/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtremeAtlas
public import PhyslibElectromagnetism.Curved.SphericalPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connectivity through the double horizons

In each rotating piece one can reach the north pole at positive radius
while avoiding the ring. A path across either one of the two open
components joins neighbouring levels in the quotient.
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

open Spherical

private theorem directions (x y : Sky) : Joined x y := by
  let : PathConnectedSpace Sky := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere _ _ zero_le_one
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num
  exact PathConnectedSpace.joined x y

private def turn (x : Pieces a) (hx : x.val.2.1.2 ≠ 0) (w : Sky) : Pieces a :=
  ⟨(x.val.1,x.val.2.1,w), by
    change x.val.2.1.2 ^2 + a^2 * (w.val 2)^2 ≠ 0
    positivity⟩

private theorem reach (hm : 0 < M) (ha : a ≠ 0) (x : Pieces a) (hw : x.val.2.2.val 2 ≠ 0) :
    Joined (horizon hm a (x.val.1,0,x.val.2.2)) x := by
  let f (t : unitInterval) : Block :=
    ((t.val*x.val.2.1.1, (1-t.val)*M + t.val*x.val.2.1.2), x.val.2.2)
  have hf (t : unitInterval) : sigma a (f t).1.2 ((f t).2.val 2) ≠ 0 := by
    change (f t).1.2^2 + a^2*(x.val.2.2.val 2)^2 ≠ 0
    positivity
  have ht : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨fun t => ⟨(x.val.1,f t), hf t⟩, (continuous_const.prodMk ht).subtype_mk _⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · change (x.val.1,f 0) = (x.val.1,(0,M),x.val.2.2)
    simp [f]
  · change (x.val.1,f 1) = x.val
    simp [f]

/-- A path in a single chart, from that level's north pole to
any event of positive, zero or negative radius. -/
theorem to_pole (hm : 0 < M) (ha : a ≠ 0) (x : Pieces a) :
    Joined (horizon hm a (x.val.1,0,pole)) x := by
  by_cases hz : x.val.2.1.2 = 0
  · have hw : x.val.2.2.val 2 ≠ 0 := by
      intro he
      apply x.property
      simp [sigma,hz,he]
    have hb : Continuous (fun w => horizon hm a (x.val.1,0,w)) := by
      unfold horizon
      fun_prop
    exact ((directions pole x.val.2.2).map hb).trans (reach hm ha x hw)
  · have hc : Continuous (turn x hz) := by unfold turn; fun_prop
    exact (reach hm ha (turn x hz pole) (by simp [turn, pole])).trans
      ((directions pole x.val.2.2).map hc)

/-- Two distinguished events in each pair of levels. -/
def centre (hm : 0 < M) (a : ℝ) (b : Bool) (n : ℤ) : Tower M a :=
  if b then Weld.left (transition M a) (horizon hm a (n,0,pole))
  else Weld.right (transition M a) (horizon hm a (n,0,pole))

/-- The regular strips on the two sides meet different copies. -/
theorem link (hm : 0 < M) (ha : a ≠ 0) (n : ℤ) (b : Bool) :
    Joined (centre hm a true n) (centre hm a false (n + if b then 1 else 0)) := by
  let r := if b then M/2 else M+1
  have hr : 0 < r := by unfold r; split <;> linarith
  have hn : r ≠ M := by unfold r; split <;> linarith
  let z : Pieces a := ⟨(n,(0,r),pole), by change r^2+a^2*(pole.val 2)^2 ≠ 0; positivity⟩
  have he := (same_event M z (change M 1 z)).mpr ⟨hn,rfl⟩
  have hj : (change M 1 z).val.1 = n + if b then 1 else 0 := by
    change n + (if r < M then 1 else 0) = _
    unfold r
    cases b <;> simp [show M/2 < M by linarith]
  have L := (to_pole hm ha z).map (Weld.left_open (transition M a)).continuous
  have R := (to_pole hm ha (change M 1 z)).map (Weld.right_open (transition M a)).continuous
  rw [hj] at R
  rw [he] at L
  exact L.trans R.symm

/-- A single path component includes all reversed and advanced
charts and the two sets of disjoint degenerate horizons. -/
theorem path_connected (hm : 0 < M) (ha : a ≠ 0) : PathConnectedSpace (Tower M a) := by
  have hr (n : ℤ) : Joined (centre hm a true n) (centre hm a false n) := by
    simpa using link hm ha n false
  have hs (n : ℤ) : Joined (centre hm a true n) (centre hm a true (n+1)) :=
    (link hm ha n true).trans (hr _).symm
  have hv (n : ℤ) : Joined (centre hm a true 0) (centre hm a true n) := by
    induction n using Int.induction_on with
    | zero => exact Joined.refl _
    | succ i ih => exact ih.trans (hs _)
    | pred i ih =>
      have hj := hs (-↑i-1)
      rw [sub_add_cancel] at hj
      exact ih.trans hj.symm
  have hc (z : Tower M a) : Joined (centre hm a true 0) z := by
    rcases Weld.cover (transition M a) z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact (hv x.val.1).trans ((to_pole hm ha x).map (Weld.left_open _).continuous)
    · exact ((hv y.val.1).trans (hr _)).trans ((to_pole hm ha y).map (Weld.right_open _).continuous)
  exact ⟨⟨centre hm a true 0⟩, fun x y => (hc x).symm.trans (hc y)⟩

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
