/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtremeShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular transition for the extremal extension

Use a reflection of the unit sphere followed by a radius-dependent
rotation. It is an involution for every direction, including the axes.
This puts no quotient topology on a multi-valued angle.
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

/-- Reverse longitude while fixing the polar cosine. -/
def mirror (w : Sky) : Sky :=
  ⟨!₂[w.val 0,-w.val 1,w.val 2], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simpa [Fin.sum_univ_succ,add_assoc] using Spherical.unit w⟩

/-- Continuous at both axes. -/
theorem mirror_cont : Continuous mirror := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- Two applications of the angular change cancel. -/
theorem undo (w : Sky) (t : ℝ) : spin t (mirror (spin t (mirror w))) = w := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [spin,mirror]
  · linear_combination w.val 0 * Real.sin_sq_add_cos_sq t
  · linear_combination w.val 1 * Real.sin_sq_add_cos_sq t

/-- Spherical change from advanced to reversed retarded coordinates. -/
def swap (M a : ℝ) (z : Block) : Block :=
  ((2*starTime M a z.1.2-z.1.1,z.1.2), spin (2*starAngle M a z.1.2) (mirror z.2))

/-- Exact involution at all radii where the change is used. -/
theorem swap_twice (M a : ℝ) (z : Block) : swap M a (swap M a z) = z := by
  simp [swap, undo]

/-- The transition is continuous on each side of the horizon. -/
theorem swap_cont (a : ℝ) {z : Block} (hn : z.1.2 ≠ M) : ContinuousAt (swap M a) z := by
  have ht : ContinuousAt (fun x : Block => 2*starTime M a x.1.2-x.1.1) z := by
    unfold starTime
    fun_prop (disch := exact sub_ne_zero.mpr hn)
  have hs : ContinuousAt (fun x : Block => 2*starAngle M a x.1.2) z := by
    unfold starAngle
    fun_prop (disch := exact sub_ne_zero.mpr hn)
  exact (ht.prodMk_nhds (continuous_snd.comp continuous_fst).continuousAt).prodMk_nhds
    (spin_cont.continuousAt.comp (hs.prodMk_nhds (mirror_cont.comp continuous_snd).continuousAt))

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
