/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial data on the entire spherical tower

The quotient has a continuous radius and a positive Σ. Each family
is the full preimage of its defining interval. A continuous path with
limiting radius in one of the intervals therefore stays in one level
of that family on its final segment.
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

variable {k T : ℝ} {I : Set ℝ}
open Spherical

/-- Bounds on the area factor, including the poles. -/
theorem scale_bounds (z : Shell a h I) :
    radius h (base z)^2 ≤ scale a h (base z) ∧
    scale a h (base z) ≤ radius h (base z)^2 + a^2 := by
  have hu : base z Z₂ ^ 2 ≤ 1 := by
    change z.val.2.2.val 2 ^ 2 ≤ 1
    nlinarith [Spherical.unit z.val.2.2, sq_nonneg (z.val.2.2.val 0), sq_nonneg (z.val.2.2.val 1)]
  unfold scale sigma
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add_right (by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]) _

namespace Pair

variable (p : Pair M a Q h k)

/-- Global radius, valid on both sheets and every level. -/
def radial : p.Spacetime → ℝ :=
  Quotient.lift (Sum.elim (fun y => radius h (base y)) (fun y => radius k (base y))) (by
    rintro (y | y) (z | z) he
    · change y = z at he
      rw [he]
    · change y ∈ p.join.belt ∧ p.join.shift y = z at he
      rw [← he.2]
      exact (p.join.radial he.1).symm
    · change z ∈ p.join.belt ∧ p.join.shift z = y at he
      rw [← he.2]
      exact p.join.radial he.1
    · change y = z at he
      rw [he])

/-- Continuity across all signed transitions. -/
theorem radial_cont : Continuous p.radial := by
  apply Continuous.quotient_lift
  exact continuous_sum_dom.mpr ⟨(radius_continuous h).comp (base_cont _ _ _),
    (radius_continuous k).comp (base_cont _ _ _)⟩

/-- No chart restriction is needed for the angular inequalities. -/
theorem area_bounds (x : p.Spacetime) :
    (p.radial x)^2 ≤ p.areaFactor x ∧ p.areaFactor x ≤ (p.radial x)^2+a^2 := by
  rcases Weld.cover p.join.physical x with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> exact scale_bounds y

/-- Positive conversion factor from affine to Mino time. -/
def clock (x : p.Spacetime) := (p.areaFactor x)⁻¹

/-- Bounds independent of the choice of angular chart. -/
theorem clock_bounds (x : p.Spacetime) :
    0 < p.clock x ∧ p.clock x * (p.radial x)^2 ≤ 1 ∧
      1 ≤ p.clock x * ((p.radial x)^2 + a^2) := by
  obtain ⟨hl,hu⟩ := p.area_bounds x
  have he : 0 < p.areaFactor x := lt_of_le_of_ne ((sq_nonneg _).trans hl) (p.area_ne x).symm
  exact ⟨inv_pos.mpr he, (inv_mul_le_iff₀ he).mpr (by simpa using hl),
    (le_inv_mul_iff₀ he).mpr (by simpa using hu)⟩

/-- With nonzero charge a finite scalar limit gives a finite limit
of the conversion factor. This does not presume a bound on r. -/
theorem clock_limit {γ : ℝ → p.Spacetime} {c : ℝ} (hq : Q ≠ 0)
    (hc : Tendsto (p.invariant ∘ γ) (𝓝[<] T) (𝓝 c)) :
    ∃ b, Tendsto (p.clock ∘ γ) (𝓝[<] T) (𝓝 b) := by
  refine ⟨_, (hc.div_const (4*Q^4)).sqrt.sqrt.congr' ?_⟩
  filter_upwards with t
  have he : p.invariant (γ t) / (4*Q^4) = ((p.clock (γ t))^2)^2 := by
    have hn := p.area_ne (γ t)
    unfold invariant clock
    field_simp
  simp only [Function.comp_apply, he, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (p.clock_bounds _).1.le]

/-- All events above the inner horizon have outer representatives. -/
theorem outer_range (x : p.Spacetime) (hx : k < p.radial x) :
    x ∈ range (Weld.left p.join.physical) := by
  rcases Weld.cover p.join.physical x with h | ⟨y,rfl⟩
  · exact h
  · exact ⟨_, ((Weld.overlap_symm p.join.physical _ y).mpr ⟨hx, rfl⟩).symm⟩

/-- All events below the outer horizon have inner representatives. -/
theorem inner_range (x : p.Spacetime) (hx : p.radial x < h) :
    x ∈ range (Weld.right p.join.physical) := by
  rcases Weld.cover p.join.physical x with ⟨y,rfl⟩ | h
  · exact ⟨_, ((Weld.overlap p.join.physical y _).mpr ⟨hx, rfl⟩).symm⟩
  · exact h

/-- Sum of the roots. -/
theorem sum_roots (p : Pair M a Q h k) : h+k = 2*M := by
  have hs := p.outer.root
  have ht := p.inner.root
  unfold delta at *
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (h-k)*(h+k-2*M) = 0 by linear_combination hs - ht)).resolve_left
    (sub_ne_zero.mpr p.ordered.ne')

end Pair

/-- The level number stabilises in any one family containing a full
final segment of a continuous path. -/
theorem fixed_level {E : Type*} [TopologicalSpace E] {f : Shell a h I → E}
    (he : IsOpenEmbedding f) {γ : ℝ → E}
    (hc : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t)
    (hr : ∀ᶠ t in 𝓝[<] T, γ t ∈ range f) :
    ∃ (z : ℝ → Shell a h I) (n : ℤ),
      (∀ᶠ t in 𝓝[<] T, f (z t) = γ t) ∧ (∀ᶠ t in 𝓝[<] T, (z t).val.1 = n) := by
  obtain ⟨y,hy,hf⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hc.and hr)
  obtain ⟨t,ht⟩ := exists_between (show y < T from hy)
  let : Nonempty (Shell a h I) := ⟨(hf ht).2.choose⟩
  let z := Function.invFun f ∘ γ
  have hz : EqOn (f ∘ z) γ (Ioo y T) := fun _ hx => Function.invFun_eq (hf hx).2
  have hzc : ContinuousOn z (Ioo y T) :=
    he.isEmbedding.continuousOn_iff.mpr
      ((show ContinuousOn γ (Ioo y T) from fun _ hx =>
        (hf hx).1.continuousWithinAt).congr hz)
  have hd : ContinuousOn (fun s => (z s).val.1) (Ioo y T) :=
    (continuous_fst.comp continuous_subtype_val).comp_continuousOn hzc
  exact ⟨z, (z t).val.1, Filter.mem_of_superset (Ioo_mem_nhdsLT hy) (fun _ hx => hz hx),
    Filter.mem_of_superset (Ioo_mem_nhdsLT hy) (fun _ hx => isPreconnected_Ioo.constant hd hx ht)⟩

end PhyslibElectromagnetism.Curved.Kruskal
