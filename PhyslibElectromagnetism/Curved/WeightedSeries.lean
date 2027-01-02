/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.WaveSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Convergent infinite superpositions on an open chart

An exhaustion by compact sets gives a common positive sequence of
amplitude bounds for any countable family of C¹ fields. The bounds need
only hold eventually. This allows arbitrary changes to finitely many
coefficients, for instance to ensure a nonzero field at a given event.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Set

variable {U : Set (SpaceTime 3)} {F : ℕ → SpaceTime 3 → Tensor}

/-- Absolute convergence at each point and normal convergence of
the first derivatives in a neighbourhood of each point. -/
def LocallyNormal (U : Set (SpaceTime 3)) (F : ℕ → SpaceTime 3 → Tensor) : Prop :=
  ∀ x ∈ U, (∀ i j, Summable fun n => F n x i j) ∧
    ∃ s, x ∈ s ∧ IsOpen s ∧ IsPreconnected s ∧ s ⊆ U ∧ Normal s F

/-- Sufficient local regularity to choose convergent coefficients. -/
def FirstOrder (U : Set (SpaceTime 3)) (F : ℕ → SpaceTime 3 → Tensor) : Prop :=
  ∀ n, ∀ x ∈ U, ∀ i j, ContDiffAt ℝ 1 (fun y => F n y i j) x

private def size (G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  ∑ i, ∑ j, (‖G x i j‖ + ‖fderiv ℝ (fun y => G y i j) x‖)

private theorem majorise (G : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j : Idx) :
    ‖G x i j‖ + ‖fderiv ℝ (fun y => G y i j) x‖ ≤ size G x := by
  let g (a b : Idx) := ‖G x a b‖ + ‖fderiv ℝ (fun y => G y a b) x‖
  have h (a b : Idx) : 0 ≤ g a b := by unfold g; positivity
  exact le_trans (Finset.single_le_sum (f := g i) (fun b _ => h i b) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a => ∑ b, g a b)
      (fun a _ => Finset.sum_nonneg fun b _ => h a b) (Finset.mem_univ i))

private theorem bound (hF : FirstOrder U F) (n : ℕ) {s : Set (SpaceTime 3)}
    (hc : IsCompact s) (hs : s ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, size (F n) x ≤ B := by
  have c : ContinuousOn (size (F n)) s := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _ x hx
    have h := hF n x (hs hx) i j
    exact (h.continuousAt.norm.add (h.continuousAt_fderiv (by decide)).norm).continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn c
  exact ⟨|B|, abs_nonneg _, fun x hx => (le_abs_self _).trans ((hB x hx).trans (le_abs_self B))⟩

/-- Every sequence of C¹ fields on an open chart admits strictly
positive bounds on all coefficients. Every sequence obeying the bounds
outside a finite set gives an absolutely convergent field and locally
uniformly summable derivatives throughout the chart. -/
theorem normal_weights (ho : IsOpen U) (hF : FirstOrder U F) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n ∧ w n ≤ (1/2 : ℝ)^n) ∧
      ∀ a : ℕ → ℝ, (∀ᶠ n in atTop, ‖a n‖ ≤ w n) →
        LocallyNormal U (fun n => a n • F n) := by
  have := ho.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let L (n : ℕ) := Subtype.val '' (K n)
  have sub (n : ℕ) : L n ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have comp (n : ℕ) : IsCompact (L n) := (K.isCompact n).image continuous_subtype_val
  choose B hB b using fun n i => bound hF n (comp i) (sub i)
  let t (n : ℕ) := (1/2 : ℝ)^n
  let w (n : ℕ) := t n / (1 + B n n)
  have wt (n : ℕ) : 0 < w n ∧ w n ≤ t n := by
    have h := hB n n
    have ht : 0 < t n := by unfold t; positivity
    exact ⟨div_pos ht (by positivity), div_le_self ht.le (by linarith)⟩
  refine ⟨w,wt,fun a ha x hx => ?_⟩
  obtain ⟨N,hN⟩ := K.exists_mem_nhds ⟨x,hx⟩
  have hn : L N ∈ 𝓝 x := ho.isOpenMap_subtype_val.image_mem_nhds hN
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let u (n : ℕ) := if N ≤ n ∧ ‖a n‖ ≤ w n then t n else ‖a n‖ * B n N
  have hu : Summable u := by
    have ht : Summable t := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply ht.congr_atTop
    filter_upwards [ha,eventually_ge_atTop N] with n h hw
    exact (ite_eq_left ⟨hw,h⟩).symm
  have hb (n : ℕ) (y : SpaceTime 3) (hy : y ∈ L N) : ‖a n‖ * size (F n) y ≤ u n := by
    unfold u
    split_ifs with h
    · have hy' : y ∈ L n := image_mono (K.subset h.1) hy
      have hn' := hB n n
      calc
        _ ≤ ‖a n‖ * (1 + B n n) := mul_le_mul_of_nonneg_left
          ((b n n y hy').trans (by linarith)) (norm_nonneg _)
        _ ≤ t n := (le_div_iff₀ (by positivity : 0 < 1 + B n n)).mp h.2
    · exact mul_le_mul_of_nonneg_left (b n N y hy) (norm_nonneg _)
  have hs (i j : Idx) : Summable (fun n => (a n • F n) x i j) := by
    apply Summable.of_norm_bounded hu
    intro n
    simp only [Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (majorise (F n) x i j)) (norm_nonneg _)).trans (hb n x (mem_of_mem_nhds hn))
  refine ⟨hs, Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball,
    (convex_ball x r).isPreconnected, hball.trans (sub N),
    ⟨x, Metric.mem_ball_self hr, hs⟩, fun i j => ⟨u,hu,fun n y hy => ?_⟩⟩
  have d := (hF n y (sub N (hball hy)) i j).differentiableAt (by decide)
  simp only [Pi.smul_apply, smul_eq_mul, fderiv_const_mul d, norm_smul]
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (majorise (F n) y i j)) (norm_nonneg _)).trans (hb n y (hball hy))

/-- Choose positive coefficients for all terms so that one specified
component of the sum is nonzero. If the first choice cancels, changing
just the first coefficient suffices. -/
theorem nonzero_series (ho : IsOpen U) (hF : FirstOrder U F)
    {x : SpaceTime 3} (hx : x ∈ U) {i j : Idx} (h₀ : F 0 x i j ≠ 0) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ (∀ᶠ n in atTop, ‖a n‖ ≤ (1/2 : ℝ)^n) ∧
      LocallyNormal U (fun n => a n • F n) ∧ series (fun n => a n • F n) x i j ≠ 0 := by
  obtain ⟨w,hw,H⟩ := normal_weights ho hF
  have h (n : ℕ) : ‖w n‖ ≤ w n := (Real.norm_of_nonneg (hw n).1.le).le
  have hw' := H w (Eventually.of_forall h)
  by_cases hz : series (fun n => w n • F n) x i j = 0
  · let a (n : ℕ) := if n = 0 then w 0 + 1 else w n
    have hpos (n : ℕ) : 0 < a n := by
      unfold a
      split_ifs
      · exact add_pos (hw 0).1 one_pos
      · exact (hw n).1
    have ha : ∀ᶠ n in atTop, ‖a n‖ ≤ w n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simpa [a,hn.ne'] using h n
    have ha' := H a ha
    refine ⟨a,hpos,ha.mono (fun n hn => hn.trans (hw n).2),ha',?_⟩
    unfold series at hz ⊢
    rw [((ha' x hx).1 i j).tsum_eq_zero_add]
    rw [((hw' x hx).1 i j).tsum_eq_zero_add] at hz
    simp only [a, ↓reduceIte, Nat.succ_ne_zero, Pi.smul_apply, smul_eq_mul] at hz ⊢
    intro hzero
    exact h₀ (by linarith)
  · exact ⟨w,fun n => (hw n).1,Eventually.of_forall fun n => (h n).trans (hw n).2,hw',hz⟩

end PhyslibElectromagnetism.Curved.SphericalWave
