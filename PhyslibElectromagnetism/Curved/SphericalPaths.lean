/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalAtlas
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connectivity with the axes included

Where r is nonzero we may change angular direction freely. At r = 0
we first move the radial coordinates to the bifurcation sphere,
keeping the direction fixed away from the equator. This also gives a
path from each negative sheet to all positive sheets.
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

open Set Topology Spherical
variable {I : Set ℝ} {k : ℝ}

/-- North pole of the horizon sphere. -/
def pole : Sky := ⟨!₂[0,0,1], by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩

private theorem directions (x y : Sky) : Joined x y := by
  let : PathConnectedSpace Sky := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere _ _ zero_le_one
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num
  exact PathConnectedSpace.joined x y

private def turn (y : Shell a h I) (hr : radius h (base y) ≠ 0) (w : Sky) : Shell a h I :=
  ⟨(y.val.1,y.val.2.1,w), y.property.1, by
    change (radius h (base y))^2 + a^2*(w.val 2)^2 ≠ 0
    positivity⟩

private theorem same_angle (hr : 0 < h) (hi : h ∈ I) (hc : Convex ℝ I) (ha : a ≠ 0)
    (z : Shell a h I) (hw : z.val.2.2.val 2 ≠ 0) :
    Joined (bifurcate a hr hi z.val.1 z.val.2.2) z := by
  let f (t : unitInterval) : Block :=
    ((t.val*z.val.2.1.1, t.val*z.val.2.1.2), z.val.2.2)
  have hf : ∀ t, f t ∈ patch a h I := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [show radius h (read (f t)) =
          (1-t.val^2) • h + t.val^2 • radius h (base z) by
        simp [radius, base, offset, Spherical.read, principal, f]; ring]
      exact hc hi z.property.1 (by nlinarith [t.property.1, t.property.2]) (sq_nonneg _) (by ring)
    · change radius h (read (f t))^2 + a^2*(z.val.2.2.val 2)^2 ≠ 0
      positivity
  have ht : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨fun t => ⟨(z.val.1,f t), hf t⟩, (continuous_const.prodMk ht).subtype_mk _⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · change (z.val.1,f 0) = (z.val.1,(0,0),z.val.2.2)
    simp [f]
  · change (z.val.1,f 1) = z.val
    simp [f]

/-- The regular part at fixed level is path connected through the
bifurcation sphere when the spin is nonzero. -/
theorem shell_joined (hr : 0 < h) (hi : h ∈ I) (hc : Convex ℝ I) (ha : a ≠ 0)
    (z : Shell a h I) : Joined (bifurcate a hr hi z.val.1 pole) z := by
  by_cases hz : radius h (base z) = 0
  · have hw : z.val.2.2.val 2 ≠ 0 := by
      intro he
      apply z.property.2
      change radius h (base z)^2 + a^2*(z.val.2.2.val 2)^2 = 0
      simp [hz, he]
    have hb : Continuous (bifurcate a hr hi z.val.1) := by
      unfold bifurcate
      fun_prop
    exact ((directions pole z.val.2.2).map hb).trans (same_angle hr hi hc ha z hw)
  · have hc' : Continuous (turn z hz) := by unfold turn; fun_prop
    exact (same_angle hr hi hc ha (turn z hz pole) (by simp [turn, pole])).trans
      ((directions pole z.val.2.2).map hc')

namespace Pair

variable (p : Pair M a Q h k)

/-- Inner bifurcation point on the axis. -/
def innerPole (n : ℤ) : p.Spacetime :=
  Weld.right p.join.physical (bifurcate a p.positive p.ordered n pole)

/-- The signs on the common strip connect the two neighbouring levels. -/
theorem link (ha : a ≠ 0) (n : ℤ) (b : Bool) :
    Joined (p.spheres (n,pole)) (p.innerPole (n + if b then 0 else 1)) := by
  let w : Block := ((if b then 1 else -1, if b then (k-h)/2 else (h-k)/2),pole)
  have hw : radius h (read w) = (k+h)/2 := by
    cases b <;> simp [w, radius, offset, Spherical.read, principal] <;> ring
  have hw' : side (read w) = b := by
    cases b <;> simp [w, side, Spherical.read, principal]
  have hq : 0 < radius h (read w) := by rw [hw]; linarith [p.positive, p.ordered]
  let z : Shell a h (Ioi k) := ⟨(n,w),
    show k < radius h (read w) by linarith [p.ordered],
    show scale a h (read w) ≠ 0 by unfold scale sigma; positivity⟩
  have hz : z ∈ p.join.belt := show radius h (read w) < h by linarith [p.ordered]
  have he : Weld.left p.join.physical z = Weld.right p.join.physical (p.join.shift z) :=
    (Weld.overlap _ _ _).mpr ⟨hz, rfl⟩
  have hj : (p.join.shift z).val.1 = n + if b then 0 else 1 := by
    rw [p.join.shift_eq hz]
    change n + (if side (read w) then 0 else 1) = _
    rw [hw']
  have L := (shell_joined (p.positive.trans p.ordered) p.ordered (convex_Ioi k) ha z).map
    (Weld.left_open p.join.physical).continuous
  have R := (shell_joined p.positive p.ordered (convex_Iio h) ha (p.join.shift z)).map
    (Weld.right_open p.join.physical).continuous
  rw [hj] at R
  rw [he] at L
  exact L.trans R.symm

/-- A single path component through both horizons, all angles and all
integer levels, including the negative-radius regions. -/
theorem path_connected (ha : a ≠ 0) : PathConnectedSpace p.Spacetime := by
  have ha' (n : ℤ) : Joined (p.spheres (n,pole)) (p.innerPole n) := by
    simpa using p.link ha n true
  have hs (n : ℤ) : Joined (p.spheres (n,pole)) (p.spheres (n+1,pole)) :=
    (p.link ha n false).trans (ha' _).symm
  have hv (n : ℤ) : Joined (p.spheres (0,pole)) (p.spheres (n,pole)) := by
    induction n using Int.induction_on with
    | zero => exact Joined.refl _
    | succ i ih => exact ih.trans (hs _)
    | pred i ih =>
      have hj := hs (-↑i-1)
      rw [sub_add_cancel] at hj
      exact ih.trans hj.symm
  have hc (z : p.Spacetime) : Joined (p.spheres (0,pole)) z := by
    rcases Weld.cover p.join.physical z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (hv x.val.1).trans ((shell_joined (p.positive.trans p.ordered) p.ordered
        (convex_Ioi k) ha x).map (Weld.left_open _).continuous)
    · exact ((hv y.val.1).trans (ha' _)).trans ((shell_joined p.positive p.ordered
        (convex_Iio h) ha y).map (Weld.right_open _).continuous)
  exact ⟨⟨p.spheres (0,pole)⟩, fun x y => (hc x).symm.trans (hc y)⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
