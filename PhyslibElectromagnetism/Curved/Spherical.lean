/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Tower
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical horizon coordinates

Pass from the real azimuth to the physical two-sphere. A change of
co-rotating azimuth acts by a rotation, defined even at the poles.
The radial coordinates and rotation angle are read directly from the
signed Kerr–Newman transition. The angle adds on overlaps before
passing to the periodic quotient.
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

open Set Topology Metric
namespace Spherical

/-- Cartesian representation of the angular sphere, with u last. -/
abbrev Sky := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Domain coordinates V, U and the entire sphere. -/
abbrev Block := (ℝ × ℝ) × Sky

/-- The unit constraint on the three angular variables. -/
theorem unit (w : Sky) : w.val 0 ^ 2 + w.val 1 ^ 2 + w.val 2 ^ 2 = 1 := by
  have hw : ‖w.val‖ = 1 := by simp
  simpa [Fin.sum_univ_succ, add_assoc] using
    ((EuclideanSpace.norm_sq_eq w.val).symm.trans (show ‖w.val‖^2 = 1 by rw [hw, one_pow]))

/-- Rotation by the co-rotating azimuth offset. -/
def spin (t : ℝ) (w : Sky) : Sky :=
  ⟨!₂[w.val 0 * Real.cos t - w.val 1 * Real.sin t,
    w.val 0 * Real.sin t + w.val 1 * Real.cos t, w.val 2], by
    rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simp [Fin.sum_univ_succ]
    linear_combination (w.val 0 ^ 2 + w.val 1 ^ 2) * Real.sin_sq_add_cos_sq t + unit w⟩

/-- No longitude is needed to define the continuous change of angle. -/
theorem spin_cont : Continuous (fun z : ℝ × Sky => spin z.1 z.2) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- Inverse rotations cancel including at both fixed points. -/
theorem spin_cancel (t : ℝ) (w : Sky) : spin (-t) (spin t w) = w := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [spin]
  · linear_combination w.val 0 * Real.sin_sq_add_cos_sq t
  · linear_combination w.val 1 * Real.sin_sq_add_cos_sq t

/-- Read off the two radial components and the cosine of latitude,
using zero as the origin for computing an azimuth increment. -/
def read (z : Block) : SpaceTime 3 := principal z.1.1 (z.2.val 2) 0 z.1.2

/-- The ordinary coordinate projection is continuous. -/
theorem read_cont : Continuous read := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuous_coords
  intro i
  fin_cases i <;> simp [read, principal] <;> fun_prop

/-- Signed transition with a physical angular sphere. -/
def move (M a h k : ℝ) (z : Block) : Block :=
  let y := changeRoot M a h k (read z)
  ((y V₀, y U₁), spin (y P₃) z.2)

/-- The lifted transformation forgets just the new azimuth. -/
theorem read_move (M a h k : ℝ) (z : Block) (i : Idx) :
    read (move M a h k z) i = if i = P₃ then 0 else changeRoot M a h k (read z) i := by
  fin_cases i <;> simp [move, read, spin, principal]

/-- Radius is well defined at an overlap of the physical charts. -/
theorem radius_move (M a h k : ℝ) (z : Block) :
    radius k (read (move M a h k z)) = radius h (read z) := by
  rw [← radius_change M a h k (read z)]
  simp [radius, offset, read_move]

/-- The angular cosine is unchanged by the transition. -/
theorem latitude_move (M a h k : ℝ) (z : Block) :
    read (move M a h k z) Z₂ = read z Z₂ := by simp [read_move]

/-- The sign determining the level is unchanged. -/
theorem side_move (M a h k : ℝ) (z : Block) :
    side (read (move M a h k z)) = side (read z) := by
  rw [← side_change M a h k (read z)]
  simp [side, read_move]

/-- Reversing the change gives the opposite angle and restores V and U. -/
theorem reverse {k : ℝ} (H : Simple M a Q h) (K : Simple M a Q k) (z : Block)
    (hv : read z V₀ ≠ 0) (i : Idx) :
    changeRoot M a k h (read (move M a h k z)) i =
    if i = P₃ then -changeRoot M a h k (read z) P₃ else read z i := by
  have e := congrArg (fun y : SpaceTime 3 => y i) (roundtrip H K hv)
  let y := changeRoot M a h k (read z)
  change changeRoot M a k h y i = read z i at e
  have hy : ∀ j, read (move M a h k z) j = if j = P₃ then 0 else y j := read_move _ _ _ _ _
  change _ = if i = P₃ then -y P₃ else _
  fin_cases i <;> simp [changeRoot, embed, advanced, side, radius, offset, hy] at e ⊢ <;>
    try exact e
  simp [read, principal] at e
  linarith

/-- Exact round trip on the full angular sphere. -/
theorem reversible {k : ℝ} (H : Simple M a Q h) (K : Simple M a Q k) (z : Block)
    (hv : read z V₀ ≠ 0) : move M a k h (move M a h k z) = z := by
  rw [move]
  rw [reverse H K z hv, reverse H K z hv, reverse H K z hv]
  simp [move, spin_cancel, read, principal]

/-- Continuity on the open union of both intermediate strips. -/
theorem move_cont (M a h k : ℝ) {z : Block} (hv : read z V₀ ≠ 0) :
    ContinuousAt (move M a h k) z := by
  have hc (j : Idx) := (analytic_change M a h k hv j).continuousAt.comp
    (f := read) read_cont.continuousAt
  exact ((hc V₀).prodMk_nhds (hc U₁)).prodMk_nhds
    (spin_cont.continuousAt.comp ((hc P₃).prodMk_nhds continuous_snd.continuousAt))

end Spherical

end PhyslibElectromagnetism.Curved.Kruskal
