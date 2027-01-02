/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalTower
public import PhyslibElectromagnetism.Curved.ExtensionAtlas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-dimensional charts on the physical extension

At each integer level the shell is open in a product of two real
coordinates with the unit sphere. Compose the two open embeddings
with Mathlib's stereographic charts to obtain local coordinates
without exceptional angular directions.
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

open Set Topology TopologicalSpace Spherical
variable {I : Set ℝ} {k : ℝ}

/-- Four real coordinates with the stereographic plane as the last two. -/
abbrev Model := (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)

/-- Open domain at a single level, including the angular sphere. -/
def patch (a h : ℝ) (I : Set ℝ) : Set Block :=
  {z | radius h (read z) ∈ I ∧ scale a h (read z) ≠ 0}

/-- Continuity of Σ on all radial coordinates, even at the ring. -/
theorem continuous_scale (a h : ℝ) : Continuous (scale a h) :=
  ((radius_continuous h).pow 2).add
    (continuous_const.mul ((Lorentz.Vector.coordCLM Z₂).continuous.pow 2))

/-- Only a closed set has been removed from the product domain. -/
theorem patch_open (a h : ℝ) (ho : IsOpen I) : IsOpen (patch a h I) :=
  (ho.preimage ((radius_continuous h).comp read_cont)).inter
    (isOpen_ne_fun ((continuous_scale a h).comp read_cont) continuous_const)

/-- A level in the union of the spherical charts. -/
def place (n : ℤ) (x : patch a h I) : Shell a h I := ⟨(n,x.val),x.property⟩

/-- Each individual level embeds as an open subset. -/
theorem place_open (a h : ℝ) (ho : IsOpen I) (n : ℤ) :
    IsOpenEmbedding (place (a := a) (h := h) (I := I) n) :=
  (level_open (E := Block) n).restrict
    (t := {p : ℤ × Block | p.2 ∈ patch a h I}) (fun _ hp => hp) (patch_open a h ho)

namespace Pair

variable (p : Pair M a Q h k)

/-- Every point lies in the image of an open subset of ℝ² × S². -/
theorem block_nhds (x : p.Spacetime) :
    ∃ U : Set Block, IsOpen U ∧ ∃ f : U → p.Spacetime,
      IsOpenEmbedding f ∧ x ∈ range f := by
  rcases Weld.cover p.join.physical x with ⟨⟨⟨n,z⟩,hz⟩,rfl⟩ | ⟨⟨⟨n,z⟩,hz⟩,rfl⟩
  · exact ⟨_, patch_open a h isOpen_Ioi, _,
      (Weld.left_open _).comp (place_open a h isOpen_Ioi n), ⟨⟨z,hz⟩, rfl⟩⟩
  · exact ⟨_, patch_open a k isOpen_Iio, _,
      (Weld.right_open _).comp (place_open a k isOpen_Iio n), ⟨⟨z,hz⟩, rfl⟩⟩

/-- Four-dimensional local coordinates even at a pole of the horizon. -/
theorem stereographic (x : p.Spacetime) :
    ∃ e : OpenPartialHomeomorph p.Spacetime Model, x ∈ e.source := by
  obtain ⟨U, hu, f, hf, y, rfl⟩ := p.block_nhds x
  let : Nonempty U := ⟨y⟩
  let i := hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let j := (OpenPartialHomeomorph.refl (ℝ × ℝ)).prod
    (chartAt (EuclideanSpace ℝ (Fin 2)) y.val.2)
  refine ⟨(i.trans j).lift_openEmbedding hf, ⟨y, ?_, rfl⟩⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by simp [i], Set.mem_univ _, mem_chart_source _ _⟩

/-- Mathlib charted space for the two spherical families glued in the middle. -/
@[instance_reducible] def atlas : ChartedSpace Model p.Spacetime where
  atlas := Set.range fun x => (p.stereographic x).choose
  chartAt x := (p.stereographic x).choose
  mem_chart_source x := (p.stereographic x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
