/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Tower
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topology of the horizon extension

The two families of coordinate domains are open and second countable.
Localising the open embeddings at a chosen integer gives charts with
model space Physlib's four-dimensional spacetime. The two transition
functions are computed in HorizonStrip. No points on the excluded
axes are used in this atlas.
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

open Set TopologicalSpace Topology
variable {I : Set ℝ} {k : ℝ}

/-- Inclusion of an individual sheet in an integer family. -/
theorem level_open {E : Type*} [TopologicalSpace E] (n : ℤ) :
    IsOpenEmbedding (fun x : E => (n, x)) := by
  refine .of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_id)
    (fun _ _ e => congrArg Prod.snd e) ?_
  intro s hs
  rw [show (fun x : E => (n, x)) '' s = {n} ×ˢ s by
    ext ⟨m,y⟩
    simp [eq_comm, and_comm]]
  exact (isOpen_discrete _).prod hs

/-- Model neighbourhood in one fixed copy. -/
def domain (a h : ℝ) (I : Set ℝ) :=
  {x : SpaceTime 3 | radius h x ∈ I ∧ valid a h x ∧ x Z₂ ∈ Ioo (-1) 1}

/-- A copy of the signed coordinate chart has open domain. -/
theorem domain_open (a h : ℝ) (ho : IsOpen I) : IsOpen (domain a h I) :=
  (region_open a h ho).preimage (level_open 0).continuous

/-- Inclusion into the disjoint union at fixed level. -/
def level (n : ℤ) (x : domain a h I) : Region a h I := ⟨(n, x.val), x.property⟩

/-- The discrete level does not add a dimension to the local charts. -/
theorem level_embedding (a h : ℝ) (ho : IsOpen I) (n : ℤ) :
    IsOpenEmbedding (level (a := a) (h := h) (I := I) n) :=
  (level_open (E := SpaceTime 3) n).restrict
    (t := {p : ℤ × SpaceTime 3 | radius h p.2 ∈ I ∧ valid a h p.2 ∧ p.2 Z₂ ∈ Ioo (-1) 1})
    (fun _ hp => hp) (domain_open a h ho)

namespace Pair

variable (p : Pair M a Q h k)

/-- Countably many regions still give a second countable space. -/
theorem countable_basis : SecondCountableTopology p.Extension := by
  apply TopologicalSpace.Quotient.secondCountableTopology
  exact isOpenMap_sum.mpr ⟨p.outer_open.isOpenMap, p.inner_open.isOpenMap⟩

/-- Every quotient point is in a four-dimensional open chart. -/
theorem neighbourhood (x : p.Extension) :
    ∃ U : Set (SpaceTime 3), IsOpen U ∧ ∃ f : U → p.Extension,
      IsOpenEmbedding f ∧ x ∈ range f := by
  rcases Weld.cover p.join.transition x with ⟨⟨⟨n,z⟩,hz⟩,rfl⟩ | ⟨⟨⟨n,z⟩,hz⟩,rfl⟩
  · exact ⟨_, domain_open a h isOpen_Ioi, _,
      p.outer_open.comp (level_embedding a h isOpen_Ioi n), ⟨⟨z,hz⟩, rfl⟩⟩
  · exact ⟨_, domain_open a k isOpen_Iio, _,
      p.inner_open.comp (level_embedding a k isOpen_Iio n), ⟨⟨z,hz⟩, rfl⟩⟩

/-- Local coordinates on the quotient near an arbitrary point. -/
theorem local_chart (x : p.Extension) :
    ∃ e : OpenPartialHomeomorph p.Extension (SpaceTime 3), x ∈ e.source := by
  obtain ⟨U, hu, f, hf, y, rfl⟩ := p.neighbourhood x
  let : Nonempty U := ⟨y⟩
  let i := hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  exact ⟨i.lift_openEmbedding hf, ⟨y, by simp [i], rfl⟩⟩

/-- A Mathlib charted space on the glued quotient, modelled on four
real coordinates. Its underlying topology is the quotient topology. -/
@[instance_reducible] def charts : ChartedSpace (SpaceTime 3) p.Extension where
  atlas := Set.range fun x => (p.local_chart x).choose
  chartAt x := (p.local_chart x).choose
  mem_chart_source x := (p.local_chart x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
