/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalAtlas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation and escape in the charged spherical tower

The scalar 4Q⁴/Σ⁴ computed on the advanced chart extends to the entire
tower. On finitely many levels a simultaneous bound on V, U and this
scalar cuts out a compact set if we use the outer chart above the middle
radius and the inner chart below it. In particular a new endpoint in
any Hausdorff extension carrying a continuous scalar agreeing with
Ricci square must escape every such coordinate bound. No uniform
bound along all incomplete geodesics is assumed or concluded here.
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

open Set Topology Filter Spherical
variable {I J : Set ℝ} {k : ℝ}

namespace Join

variable (e : Join M a Q h k I J)

/-- The two angular representations give the same Σ. -/
theorem same_scale {y : Shell a h I} (hy : y ∈ e.belt) :
    scale a h (base y) = scale a k (base (e.shift y)) := by
  simp only [base, e.shift_eq hy, scale, radius_move, latitude_move]

end Join

namespace Pair

variable (p : Pair M a Q h k)

/-- Σ as a single function on the quotient. -/
def areaFactor : p.Spacetime → ℝ :=
  Quotient.lift (Sum.elim (fun y => scale a h (base y)) (fun y => scale a k (base y))) (by
    rintro (y | y) (z | z) he
    · change y = z at he
      rw [he]
    · change y ∈ p.join.belt ∧ p.join.shift y = z at he
      rw [← he.2]
      exact p.join.same_scale he.1
    · change z ∈ p.join.belt ∧ p.join.shift z = y at he
      rw [← he.2]
      exact (p.join.same_scale he.1).symm
    · change y = z at he
      rw [he])

/-- The removed locus is exactly where Σ would vanish. -/
theorem area_ne (x : p.Spacetime) : p.areaFactor x ≠ 0 := by
  rcases Weld.cover p.join.physical x with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> exact y.property.2

/-- The area factor is continuous across every seam. -/
theorem area_cont : Continuous p.areaFactor := by
  apply Continuous.quotient_lift
  exact continuous_sum_dom.mpr ⟨(continuous_scale a h).comp (base_cont _ _ _),
    (continuous_scale a k).comp (base_cont _ _ _)⟩

/-- Continuous continuation of the Ricci square from the advanced metric. -/
def invariant (x : p.Spacetime) := 4*Q^4 / p.areaFactor x ^ 4

/-- The scalar stays continuous at the bifurcations and at the axes. -/
theorem invariant_cont : Continuous p.invariant :=
  continuous_const.div (p.area_cont.pow 4) (fun x => pow_ne_zero 4 (p.area_ne x))

/-- Agreement with the tensor contraction wherever the advanced
metric is evaluated at matching radius and polar cosine. -/
theorem agreement (z : p.Spacetime) (hx : Ingoing.regular a x)
    (hs : p.areaFactor z = weight a x) :
    p.invariant z = ricciSquare (Ingoing.chart M a Q) x := by
  rw [invariant, hs, invariant_eq M Q hx]

end Pair

/-- Bounds on level and on the two radial coordinates. Angles vary freely. -/
def box (N : ℤ) (B : ℝ) : Set (ℤ × Block) :=
  Icc (-N) N ×ˢ ((Icc (-B) B ×ˢ Icc (-B) B) ×ˢ univ)

/-- Finite truncation in a closed radial range, with curvature bounded above. -/
def slab (a h Q : ℝ) (J : Set ℝ) (N : ℤ) (B C : ℝ) : Set (ℤ × Block) :=
  box N B ∩ {z | radius h (read z.2) ∈ J ∧ 4*Q^4 ≤ C*scale a h (read z.2)^4}

/-- Closed curvature cutoffs give compact sets without removing any poles. -/
theorem compact_slab (a h Q : ℝ) (hc : IsClosed J) (N : ℤ) (B C : ℝ) :
    IsCompact (slab a h Q J N B C) := by
  have hb : IsCompact (box N B) :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)
  have hr : Continuous (fun z : ℤ × Block => read z.2) := read_cont.comp continuous_snd
  exact hb.inter_right ((hc.preimage ((radius_continuous h).comp hr)).inter
    (isClosed_le continuous_const (continuous_const.mul (((continuous_scale a h).comp hr).pow 4))))

/-- Nonzero charge lets us lift the whole compact slab to the regular
region. The inequality excludes the singular ring even in the closure. -/
theorem compact_lift (a h : ℝ) (hq : Q ≠ 0) (hc : IsClosed J) (hi : J ⊆ I)
    (N : ℤ) (B C : ℝ) :
    IsCompact ((fun z : Shell a h I => z.val) ⁻¹' slab a h Q J N B C) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [image_preimage_eq_of_subset]
  · exact compact_slab _ _ _ hc _ _ _
  · rintro z ⟨_, hz, hk⟩
    have hs : scale a h (read z.2) ≠ 0 := by
      intro he
      rw [he] at hk
      have hp : 0 < 4*Q^4 := by positivity
      linarith
    exact ⟨⟨z, hi hz, hs⟩, rfl⟩

namespace Pair

variable (p : Pair M a Q h k)

/-- Use the chart of the nearer root, allowing both at the midpoint.
This avoids spurious coordinate growth near the other root. -/
def window (N : ℤ) (B : ℝ) : Set p.Spacetime :=
  (Weld.left p.join.physical '' {z | z.val ∈ box N B ∧ (h+k)/2 ≤ radius h (base z)}) ∪
  (Weld.right p.join.physical '' {z | z.val ∈ box N B ∧ radius k (base z) ≤ (h+k)/2})

private theorem bounds (y : ℤ × Block) : ∃ N B, y ∈ box N B := by
  refine ⟨|y.1|, max |y.2.1.1| |y.2.1.2|, ⟨neg_abs_le _, le_abs_self _⟩, ⟨?_, ?_⟩, mem_univ _⟩
  · exact abs_le.mp (le_max_left _ _)
  · exact abs_le.mp (le_max_right _ _)

/-- Every event belongs to some finite window. -/
theorem exhaustion (x : p.Spacetime) : ∃ N B, x ∈ p.window N B := by
  have ho := p.ordered
  rcases Weld.cover p.join.physical x with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · rcases le_total ((h+k)/2) (radius h (base z)) with hz | hz
    · obtain ⟨N,B,hb⟩ := bounds z.val
      exact ⟨N,B,Or.inl ⟨z, ⟨hb,hz⟩, rfl⟩⟩
    · have hs : z ∈ p.join.belt := show radius h (base z) < h by linarith
      obtain ⟨N,B,hb⟩ := bounds (p.join.shift z).val
      exact ⟨N,B,Or.inr ⟨_, ⟨hb,(p.join.radial hs).trans_le hz⟩,
        ((Weld.overlap p.join.physical z _).mpr ⟨hs,rfl⟩).symm⟩⟩
  · rcases le_total (radius k (base z)) ((h+k)/2) with hz | hz
    · obtain ⟨N,B,hb⟩ := bounds z.val
      exact ⟨N,B,Or.inr ⟨z, ⟨hb,hz⟩, rfl⟩⟩
    · have hs : z ∈ p.join.rev.belt := show k < radius k (base z) by linarith
      obtain ⟨N,B,hb⟩ := bounds (p.join.rev.shift z).val
      exact ⟨N,B,Or.inl ⟨_, ⟨hb,hz.trans_eq (p.join.rev.radial hs).symm⟩,
        (Weld.overlap p.join.physical _ z).mpr ⟨p.join.rev.inside hs,
          p.join.physical.right_inv hs⟩⟩⟩

/-- Curvature-bounded windows are compact, on both sides of either horizon. -/
theorem compact_window (hq : Q ≠ 0) (N : ℤ) (B C : ℝ) :
    IsCompact (p.window N B ∩ {x | p.invariant x ≤ C}) := by
  have ho := p.ordered
  have hl : Ici ((h+k)/2) ⊆ Ioi k := fun r hr => by
    change (h+k)/2 ≤ r at hr
    exact show k < r by linarith
  have hu : Iic ((h+k)/2) ⊆ Iio h := fun r hr => by
    change r ≤ (h+k)/2 at hr
    exact show r < h by linarith
  have hL := (compact_lift a h hq isClosed_Ici hl N B C).image
    (Weld.left_open p.join.physical).continuous
  have hR := (compact_lift a k hq isClosed_Iic hu N B C).image
    (Weld.right_open p.join.physical).continuous
  convert hL.union hR using 1
  symm
  rw [window, union_inter_distrib_right, ← image_inter_preimage, ← image_inter_preimage]
  congr 2
  · ext z
    have hn := z.property.2
    change _ ∧ _ ∧ _ ↔ (_ ∧ _) ∧ 4*Q^4 / scale a h (read z.val.2)^4 ≤ C
    rw [div_le_iff₀ (pow_pos (lt_of_le_of_ne (by unfold scale sigma; positivity) (Ne.symm hn)) 4), and_assoc]
    rfl
  · ext z
    have hn := z.property.2
    change _ ∧ _ ∧ _ ↔ (_ ∧ _) ∧ 4*Q^4 / scale a k (read z.val.2)^4 ≤ C
    rw [div_le_iff₀ (pow_pos (lt_of_le_of_ne (by unfold scale sigma; positivity) (Ne.symm hn)) 4), and_assoc]
    rfl

/-- A genuine new endpoint with finite curvature must eventually leave
each window. The curve may cross the seams arbitrarily many times.
Applies to any continuous inclusion into a Hausdorff space. -/
theorem escape {E ι : Type*} [TopologicalSpace E] [T2Space E] {l : Filter ι}
    (hq : Q ≠ 0) {f : p.Spacetime → E} (hf : Continuous f) {y : E} (hy : y ∉ range f)
    {c : ι → p.Spacetime} (he : Tendsto (fun i => f (c i)) l (𝓝 y))
    {v : ℝ} (hv : Tendsto (fun i => p.invariant (c i)) l (𝓝 v)) (N : ℤ) (B : ℝ) :
    ∀ᶠ i in l, c i ∉ p.window N B := by
  have hc := ((p.compact_window hq N B (v+1)).image hf).isClosed
  have ho := hc.isOpen_compl.mem_nhds (show y ∉ _ from fun ⟨x,_,hx⟩ => hy ⟨x,hx⟩)
  filter_upwards [he ho, hv (gt_mem_nhds (show v < v+1 by linarith))] with i hi hl
  intro hw
  exact hi ⟨c i, ⟨hw, le_of_lt hl⟩, rfl⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
