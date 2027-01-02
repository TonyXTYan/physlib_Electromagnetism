/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtremeTower
public import PhyslibElectromagnetism.Curved.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical atlas for the double root

The two embeddings are local charts after choosing coordinates on S².
On the open angular cylinder the physical gluing agrees with the
coordinate reflection used for the metric and electromagnetic field.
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

/-- The individual spherical chart omits just Σ = 0. -/
def chartSet (a : ℝ) := {z : Block | sigma a z.1.2 (z.2.val 2) ≠ 0}

/-- The chart domain is open, including over the degenerate horizon. -/
theorem chart_open (a : ℝ) : IsOpen (chartSet a) := by
  have hs : Continuous (fun z : Block => sigma a z.1.2 (z.2.val 2)) := by
    unfold sigma
    fun_prop
  exact isOpen_ne_fun hs continuous_const

/-- Use the copy labelled n. -/
def atLevel (n : ℤ) (x : chartSet a) : Pieces a := ⟨(n,x.val),x.property⟩

/-- Each level is open in the family. -/
theorem level_embedding (a : ℝ) (n : ℤ) : IsOpenEmbedding (atLevel (a := a) n) :=
  (level_open (E := Block) n).restrict (t := {p : ℤ × Block | p.2 ∈ chartSet a})
    (fun _ hp => hp) (chart_open a)

/-- Every event belongs to a regular chart. -/
theorem cover (x : Tower M a) :
    ∃ f : chartSet a → Tower M a, IsOpenEmbedding f ∧ x ∈ range f := by
  rcases Weld.cover (transition M a) x with ⟨⟨⟨n,z⟩,hz⟩,rfl⟩ | ⟨⟨⟨n,z⟩,hz⟩,rfl⟩
  · exact ⟨_, (Weld.left_open _).comp (level_embedding a n), ⟨⟨z,hz⟩, rfl⟩⟩
  · exact ⟨_, (Weld.right_open _).comp (level_embedding a n), ⟨⟨z,hz⟩, rfl⟩⟩

/-- Stereographic coordinates on the sphere give four-dimensional charts. -/
theorem local_chart (x : Tower M a) :
    ∃ e : OpenPartialHomeomorph (Tower M a) Model, x ∈ e.source := by
  obtain ⟨f, hf, y, rfl⟩ := cover x
  let : Nonempty (chartSet a) := ⟨y⟩
  let i := (chart_open a).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let j := (OpenPartialHomeomorph.refl (ℝ × ℝ)).prod
    (chartAt (EuclideanSpace ℝ (Fin 2)) y.val.2)
  refine ⟨(i.trans j).lift_openEmbedding hf, ⟨y, ?_, rfl⟩⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by simp [i], Set.mem_univ _, mem_chart_source _ _⟩

/-- A charted space on the extremal quotient with its original topology. -/
@[instance_reducible] def atlas (M a : ℝ) : ChartedSpace Model (Tower M a) where
  atlas := Set.range fun x => (local_chart x).choose
  chartAt x := (local_chart x).choose
  mem_chart_source x := (local_chart x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

/-- Standard angular projection and regular time coordinates. -/
def project (x : SpaceTime 3) (hx : x Z₂ ∈ Ioo (-1 : ℝ) 1) : Block :=
  ((x V₀,x U₁),direction hx (x P₃))

/-- The two forms of the gluing map agree before and after projection,
including the longitude reflection. -/
theorem angular (M a : ℝ) (hx : x Z₂ ∈ Ioo (-1 : ℝ) 1) :
    swap M a (project x hx) = project (reflect M a x) hx := by
  have hr : mirror (direction hx (x P₃)) = direction hx (-x P₃) := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [mirror,direction]
  refine Prod.ext rfl ?_
  change spin (2*starAngle M a (x U₁)) (mirror (direction hx (x P₃))) =
    direction hx (2*starAngle M a (x U₁)-x P₃)
  rw [hr,← add_angle,sub_eq_add_neg,add_comm]

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
