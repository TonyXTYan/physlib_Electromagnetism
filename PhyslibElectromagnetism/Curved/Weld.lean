/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing along an open strip

For the alternating Kerr–Newman regions the atlas has two families of
charts, each a disjoint union. A single open partial homeomorphism
identifies their common strips. We need an explicit equality test in
the quotient and a separation criterion at the ends of each strip.
The latter prevents a doubled horizon in the resulting space.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Weld

open Set Topology Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : OpenPartialHomeomorph X Y)

/-- Overlap relation, with no identifications inside either family. -/
def matchOn : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => x ∈ f.source ∧ f x = y
  | .inr y, .inl x => x ∈ f.source ∧ f x = y

/-- The overlap graph and its reverse are already transitively closed. -/
def seam : Setoid (X ⊕ Y) where
  r := matchOn f
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (x|y) <;> rfl
    · rintro (x|y) (z|w) h <;> simp only [matchOn] at * <;> first | exact h | exact h.symm
    · rintro (x|y) (s|t) (z|w) h k <;> simp only [matchOn] at *
      · exact h.trans k
      · exact h.symm ▸ k
      · exact f.injOn h.1 k.1 (h.2.trans k.2.symm)
      · exact ⟨h.1, h.2.trans k⟩
      · exact k ▸ h
      · exact h.2.symm.trans k.2
      · exact ⟨k.1, k.2.trans h.symm⟩
      · exact h.trans k

/-- Quotient with its final topology. -/
abbrev Space := Quotient (seam f)

/-- Inclusion of the first family of charts. -/
def left (x : X) : Space f := Quotient.mk (seam f) (.inl x)

/-- Inclusion of the second family of charts. -/
def right (y : Y) : Space f := Quotient.mk (seam f) (.inr y)

/-- Distinct points of the first family remain distinct after gluing. -/
theorem left_injective : Injective (left f) := fun _ _ h => Quotient.exact h

/-- Distinct points of the second family remain distinct after gluing. -/
theorem right_injective : Injective (right f) := fun _ _ h => Quotient.exact h

/-- Equality between the families is precisely transition on the strip. -/
theorem overlap (x : X) (y : Y) :
    left f x = right f y ↔ x ∈ f.source ∧ f x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The reverse overlap can be tested in the second chart alone. -/
theorem overlap_symm (x : X) (y : Y) :
    right f y = left f x ↔ y ∈ f.target ∧ f.symm y = x := by
  rw [eq_comm, overlap]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨f.map_source hx, f.left_inv hx⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨f.map_target hy, f.right_inv hy⟩

/-- The two inclusions cover the entire quotient. -/
theorem cover (z : Space f) : z ∈ range (left f) ∨ z ∈ range (right f) := by
  induction z using Quotient.inductionOn with
  | _ p =>
    cases p with
    | inl x => exact .inl ⟨x, rfl⟩
    | inr y => exact .inr ⟨y, rfl⟩

/-- Openness can be checked in the two families of charts. -/
theorem open_iff (s : Set (Space f)) :
    IsOpen s ↔ IsOpen (left f ⁻¹' s) ∧ IsOpen (right f ⁻¹' s) :=
  isOpen_coinduced.trans isOpen_sum_iff

/-- The first family embeds as an open subspace. -/
theorem left_open : IsOpenEmbedding (left f) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_inl)
    (left_injective f) ?_
  intro s hs
  rw [open_iff, preimage_image_eq s (left_injective f)]
  have he : right f ⁻¹' (left f '' s) = f.target ∩ f.symm ⁻¹' s := by
    ext y
    change (∃ x ∈ s, left f x = right f y) ↔ _
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨hy, rfl⟩ := (overlap_symm f x y).mp h.symm
      exact ⟨hy, hx⟩
    · exact fun h => ⟨_, h.2, ((overlap_symm f _ _).mpr ⟨h.1, rfl⟩).symm⟩
  rw [he]
  exact ⟨hs, f.isOpen_inter_preimage_symm hs⟩

/-- The second family embeds as an open subspace. -/
theorem right_open : IsOpenEmbedding (right f) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_inr)
    (right_injective f) ?_
  intro s hs
  rw [open_iff, preimage_image_eq s (right_injective f)]
  have he : left f ⁻¹' (right f '' s) = f.source ∩ f ⁻¹' s := by
    ext x
    change (∃ y ∈ s, right f y = left f x) ↔ _
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨hx, rfl⟩ := (overlap f x y).mp h.symm
      exact ⟨hx, hy⟩
    · exact fun h => ⟨_, h.2, ((overlap f _ _).mpr ⟨h.1, rfl⟩).symm⟩
  rw [he]
  exact ⟨f.isOpen_inter_preimage hs, hs⟩

private def apart {Z : Type*} [TopologicalSpace Z] (x y : Z) :=
  ∃ s t : Set Z, IsOpen s ∧ IsOpen t ∧ x ∈ s ∧ y ∈ t ∧ Disjoint s t

private theorem same {Z P : Type*} [TopologicalSpace Z] [TopologicalSpace P] [T2Space Z]
    {g : Z → P} (hg : IsOpenEmbedding g) {x y : Z} (hne : g x ≠ g y) : apart (g x) (g y) := by
  obtain ⟨s, t, hs, ht, hx, hy, hd⟩ := T2Space.t2 (fun e => hne (congrArg g e))
  refine ⟨_, _, hg.isOpenMap s hs, hg.isOpenMap t ht, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact Set.disjoint_left.mp hd hu ((hg.injective he) ▸ hv)

/-- If the remaining ends of the families are separated by a common
continuous radius, the gluing has no doubled limit points. -/
theorem hausdorff [T2Space X] [T2Space Y] {r : X → ℝ} {s : Y → ℝ}
    (hr : Continuous r) (hs : Continuous s) (he : ∀ x ∈ f.source, s (f x) = r x)
    (gap : ∀ x ∉ f.source, ∀ y ∉ f.target, s y < r x) : T2Space (Space f) := by
  have across (x : X) (y : Y) (h : left f x ≠ right f y) : apart (left f x) (right f y) := by
    by_cases hx : x ∈ f.source
    · rw [(overlap f x _).mpr ⟨hx, rfl⟩] at h ⊢
      exact same (right_open f) h
    by_cases hy : y ∈ f.target
    · rw [(overlap_symm f _ y).mpr ⟨hy, rfl⟩] at h ⊢
      exact same (left_open f) h
    obtain ⟨a, ha, hb⟩ := exists_between (gap x hx y hy)
    refine ⟨_, _, (left_open f).isOpenMap _ (isOpen_lt continuous_const hr),
      (right_open f).isOpenMap _ (isOpen_lt hs continuous_const), ⟨x, hb, rfl⟩, ⟨y, ha, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    obtain ⟨hm, rfl⟩ := (overlap f u v).mp e.symm
    exact (not_lt.mpr (le_of_eq (he u hm).symm)) (lt_trans hv hu)
  refine ⟨fun x y h => ?_⟩
  rcases cover f x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases cover f y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact same (left_open f) h
  · exact across x y h
  · obtain ⟨s, t, hs, ht, hx, hy, hd⟩ := across y x (Ne.symm h)
    exact ⟨t, s, ht, hs, hy, hx, hd.symm⟩
  · exact same (right_open f) h

end PhyslibElectromagnetism.Curved.Weld
