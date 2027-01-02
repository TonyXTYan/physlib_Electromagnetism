/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.DenseOrbit
public import PhyslibElectromagnetism.Curved.SphericalPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A maximality criterion for Kerr–Newman

Any proper open image in a connected Hausdorff space admitting a
locally connecting family of arcs has a first exit along such an arc.
The geometric hypotheses below only concern the portions of those
arcs inside the stationary solution. They do not prescribe behaviour
at the boundary of the image.

The application is conditional. To apply it to every C² isometric
extension one would still have to supply locally connecting timelike
segments and verify that their interior lifts satisfy the Hamiltonian
chart hypotheses, including for exceptional axis or horizon segments.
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

namespace Canonical

variable {Y : Type*} [TopologicalSpace Y]
variable {k : ℝ} {p : Pair M a Q h k}

/-- Joining nearby points is allowed to take two legs. This permits
a future-directed segment and a past-directed segment rather than
requiring nearby points to be chronologically related. -/
structure Arcs (Y : Type*) [TopologicalSpace Y] where
  family : Set (ℝ → Y)
  continuous : ∀ c ∈ family, ContinuousOn c (Icc 0 1)
  local_join : ∀ y : Y, ∀ᶠ x in 𝓝 y, ∃ c ∈ family, ∃ d ∈ family,
    c 0 = x ∧ c 1 = d 0 ∧ d 1 = y

/-- For an open set, continuation from the left at every potential
first exit is enough to traverse the entire arc. -/
theorem traverse {O : Set Y} (ho : IsOpen O) {c : ℝ → Y}
    (hc : ContinuousOn c (Icc 0 1)) (hx : c 0 ∈ O)
    (ext : ∀ t ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Ico 0 t, c s ∈ O) → c t ∈ O) :
    c 1 ∈ O := by
  by_contra he
  let Z := Icc (0 : ℝ) 1 ∩ c ⁻¹' Oᶜ
  have hk : IsCompact Z := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    have hp := ho.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.mp hc)
    have hs := (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedEmbedding_subtypeVal.isClosedMap _ hp
    have he : Z = Subtype.val '' ((Icc (0 : ℝ) 1).domRestrict c ⁻¹' Oᶜ) := by
      ext x
      constructor
      · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,hz⟩
    rw [he]
    exact hs
  obtain ⟨t,ht,hl⟩ := hk.exists_isLeast ⟨1, ⟨zero_le_one,le_rfl⟩,he⟩
  have hp : 0 < t := ht.1.1.lt_of_ne (by
    intro h
    apply ht.2
    rwa [← h])
  apply ht.2
  apply ext t ⟨hp,ht.1.2⟩
  intro s hs
  by_contra hn
  exact hs.2.not_ge (hl ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩,hn⟩)

/-- Open domains closed under first-exit continuation are the whole
connected target. -/
theorem Arcs.exhaust [PreconnectedSpace Y] (A : Arcs Y) {O : Set Y}
    (ho : IsOpen O) (hne : O.Nonempty)
    (ext : ∀ c ∈ A.family, ∀ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ico 0 t, c s ∈ O) → c t ∈ O) : O = univ := by
  suffices IsClosed O from (show IsClopen O from ⟨this,ho⟩).eq_univ hne
  rw [isClosed_iff_frequently]
  intro y hy
  obtain ⟨x,hx,c,hc,d,hd,h₀,he,h₁⟩ := (hy.and_eventually (A.local_join y)).exists
  have hf := traverse ho (A.continuous c hc) (h₀.symm ▸ hx) (ext c hc)
  rw [he] at hf
  exact h₁ ▸ traverse ho (A.continuous d hd) hf (ext d hd)

/-- Compatibility is tested solely on half-open initial segments
lying in the given open image. The Hamilton data can depend on this
segment and the parameter may be any affine normalisation. -/
def Compatible (p : Pair M a Q h k) (A : Arcs Y) (F : p.Spacetime → Y) :=
  ∀ c ∈ A.family, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → p.Spacetime,
    (∀ s ∈ Ico 0 t, F (γ s) = c s) →
    ∃ d w K, 0 < d.μ ∧ Trajectory p d t γ w K

/-- No proper connected Hausdorff extension with continuous Ricci
square and a locally connecting family of compatible timelike arcs.
The charge of the spacetime is nonzero. For geodesics take d.q = 0. -/
theorem maximal [T2Space Y] [PreconnectedSpace Y] (hq : Q ≠ 0)
    {F : p.Spacetime → Y} (hf : IsOpenEmbedding F)
    {S : Y → ℝ} (hs : Continuous S) (he : ∀ z, S (F z) = p.invariant z)
    (A : Arcs Y) (ha : Compatible p A F) : Function.Surjective F := by
  let : Nonempty p.Spacetime := ⟨p.spheres (0,pole)⟩
  apply range_eq_univ.mp
  apply A.exhaust hf.isOpen_range (range_nonempty F)
  intro c hc t ht hi
  let γ := Function.invFun F ∘ c
  have hγ (s : ℝ) (hs : s ∈ Ico 0 t) : F (γ s) = c s :=
    Function.invFun_eq (hi s hs)
  obtain ⟨d,w,K,hm,v⟩ := ha c hc t ht γ hγ
  have hy : Tendsto (F ∘ γ) (𝓝[<] t) (𝓝 (c t)) := by
    have hl : 𝓝[<] t ≤ 𝓝[Icc 0 1] t := by
      apply le_inf nhdsWithin_le_nhds
      rw [le_principal_iff]
      exact mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s h => ⟨h.1.le,h.2.le.trans ht.2⟩
    refine ((A.continuous c hc t ⟨ht.1.le,ht.2⟩).tendsto.mono_left hl).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s h
    exact (hγ s ⟨h.1.le,h.2⟩).symm
  exact v.endpoint hq hm hf.continuous hy hs.continuousAt he

end Canonical

end PhyslibElectromagnetism.Curved.Kruskal
