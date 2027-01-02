/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.BianchiBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Global continuation of expanding homogeneous solutions

For each finite horizon the expansion estimate bounds the range of
every trajectory with the given initial state. The polynomial right
hand side has a uniform local existence time on this compact ball.
A finite induction passes the horizon, then uniqueness identifies the
resulting trajectories on overlaps.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ a b c d t₀ u T : ℝ} {f g : ℝ → State} {x : State}

private theorem step (γ R : ℝ) (hR : 0 ≤ R) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, ∀ y : State, ‖y‖ ≤ R →
      ∃ g, g t = y ∧ ∀ s ∈ Ioo (t - 2*d) (t + 2*d), Evolves γ g s := by
  have hq := isCompact_closedBall (0 : State) (R+1)
  obtain ⟨K, hK⟩ := (smooth γ).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) hq
  obtain ⟨C, hC⟩ := hq.exists_bound_of_continuousOn (smooth γ).continuous.continuousOn
  let L : ℝ≥0 := ⟨|C| + 1, by positivity⟩
  let r : ℝ≥0 := ⟨R, hR⟩
  let A : ℝ≥0 := ⟨R+1, by positivity⟩
  let d : ℝ := 1 / (2 * (|C| + 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, ?_⟩
  intro t y hy
  let τ : Icc (t-2*d) (t+2*d) := ⟨t, by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ => rhs γ) τ 0 A r L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ z hz
      apply (hC z hz).trans
      change C ≤ |C| + 1
      linarith [le_abs_self C]
    · change (|C| + 1) * max (t+2*d-t) (t-(t-2*d)) ≤ R+1-R
      rw [show t+2*d-t = 2*d by ring, show t-(t-2*d) = 2*d by ring, max_self]
      unfold d
      field_simp
      linarith
  have hy' : y ∈ closedBall (0 : State) (↑r : ℝ) := by
    rw [mem_closedBall, dist_zero_right]
    exact hy
  obtain ⟨g, hg, dg⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hy'
  exact ⟨g, hg, fun s hs =>
    (dg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

private theorem join (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (hg : ∀ s ∈ Ioo c d, Evolves γ g s)
    (hu : u ∈ Ioo a b) (hv : u ∈ Ioo c d) (he : g u = f u) (hle : t₀ ≤ u) :
    ∃ w, w t₀ = f t₀ ∧ ∀ s ∈ Ioo a d, Evolves γ w s := by
  let w (s : ℝ) := if s ≤ u then f s else g s
  have l : EqOn w f (Iic u) := fun _ hs => ite_eq_left hs
  have r : EqOn w g (Ici u) := by
    intro s hs
    rcases (show u ≤ s from hs).eq_or_lt with e | e
    · subst s
      simp [w, he]
    · exact ite_eq_right e.not_ge
  refine ⟨w, l hle, fun s hs => ?_⟩
  unfold Evolves at *
  rcases lt_trichotomy s u with e | e | e
  · rw [l e.le]
    exact (hf s ⟨hs.1, e.trans hu.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Iic_mem_nhds e) fun _ ht => l ht)
  · subst s
    have dl : HasDerivWithinAt w (rhs γ (w u)) (Iic u) u := by
      rw [l le_rfl]
      exact (hf u hu).hasDerivWithinAt.congr_of_mem l le_rfl
    have dr : HasDerivWithinAt w (rhs γ (w u)) (Ici u) u := by
      rw [r le_rfl]
      exact (hg u hv).hasDerivWithinAt.congr_of_mem r le_rfl
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using dl.union dr
  · rw [r e.le]
    exact (hg s ⟨hv.1.trans e, hs.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ici_mem_nhds e) fun _ ht => r ht)

private theorem reach (hγ : 1 ≤ γ) (hp : Physical x) (hc : constraint x = 0)
    (he : 0 < theta x) (t₀ T : ℝ) :
    ∃ a < t₀, ∃ b > T, ∃ f, f t₀ = x ∧ ∀ s ∈ Ioo a b, Evolves γ f s := by
  let R := max ‖x‖ (boundAt x (T-t₀))
  obtain ⟨d, hd, hstep⟩ := step γ R ((norm_nonneg _).trans (le_max_left _ _))
  have h (n : ℕ) : ∃ b > min T (t₀ + n*d),
      ∃ f, f t₀ = x ∧ ∀ s ∈ Ioo (t₀-d) b, Evolves γ f s := by
    induction n with
    | zero =>
      obtain ⟨g, hg, dg⟩ := hstep t₀ x (le_max_left _ _)
      refine ⟨t₀+2*d, ?_, g, hg, fun s hs => dg s ⟨?_, hs.2⟩⟩
      · exact lt_of_le_of_lt (min_le_right _ _) (by simp; linarith)
      · linarith [hs.1]
    | succ n ih =>
      obtain ⟨b, hb, f, hf, df⟩ := ih
      by_cases hdone : T < b
      · exact ⟨b, (min_le_left _ _).trans_lt hdone, f, hf, df⟩
      let u := t₀ + n*d
      have hu : u < b := (min_lt_iff.mp hb).resolve_left hdone
      have hle : t₀ ≤ u := le_add_of_nonneg_right (by positivity)
      have hi : t₀ ∈ Ioo (t₀-d) b := ⟨sub_lt_self _ hd, hle.trans_lt hu⟩
      have hi' : u ∈ Ioo (t₀-d) b := ⟨hi.1.trans_le hle, hu⟩
      have hs : Solution γ f (t₀-d) b :=
        (solution_iff hi).mpr ⟨by rwa [hf], by rwa [hf], df⟩
      have hR := hs.bound hγ hi (by rwa [hf]) hi' hle (hu.le.trans (le_of_not_gt hdone))
      rw [hf] at hR
      obtain ⟨g, hg, dg⟩ := hstep u (f u) (hR.trans (le_max_right _ _))
      obtain ⟨w, hw, dw⟩ := join df dg hi' (by constructor <;> linarith) hg hle
      refine ⟨u+2*d, (min_le_right _ _).trans_lt ?_, w, hw.trans hf, dw⟩
      unfold u
      rw [Nat.cast_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((T-t₀)/d)
  have hl : T ≤ t₀+n*d := by linarith [(div_lt_iff₀ hd).mp hn]
  refine ⟨t₀-d, sub_lt_self _ hd, ?_⟩
  simpa only [min_eq_left hl] using h n


/-- One and the same classical solution covers every finite future time.
The interval extends a positive distance into the past of the initial
slice so that derivatives there are two-sided. This concerns comoving
proper time in the stated chart. -/
theorem future (hγ : 1 ≤ γ) (hp : Physical x) (hc : constraint x = 0)
    (he : 0 < theta x) (t₀ : ℝ) :
    ∃ a < t₀, ∃ f, f t₀ = x ∧ ∀ T > t₀, Solution γ f a T := by
  obtain ⟨a, ha, b, hb, f, hf, df⟩ := reach hγ hp hc he t₀ t₀
  have cover (T : ℝ) : ∃ d > max T t₀,
      ∃ g, g t₀ = x ∧ ∀ s ∈ Ioo a d, Evolves γ g s := by
    obtain ⟨c, hlow, d, hhigh, g, hg, dg⟩ := reach hγ hp hc he t₀ (max T t₀)
    obtain ⟨w, hw, dw⟩ := join df dg (u := t₀) ⟨ha, hb⟩
      ⟨hlow, (le_max_right _ _).trans_lt hhigh⟩ (hg.trans hf.symm) le_rfl
    exact ⟨d, hhigh, w, hw.trans hf, dw⟩
  choose d hd g hg dg using cover
  have start (s) : t₀ < d s := (le_max_right _ _).trans_lt (hd s)
  have stop (s) : s < d s := (le_max_left _ _).trans_lt (hd s)
  let F := fun s => g s s
  have agree (T s) (hs : s ∈ Ioo a (d T)) : F s = g T s := by
    have h₀ : t₀ ∈ Ioo a (min (d s) (d T)) := ⟨ha, lt_min (start s) (start T)⟩
    have h₁ : s ∈ Ioo a (min (d s) (d T)) := ⟨hs.1, lt_min (stop s) hs.2⟩
    exact unique (γ := γ)
      (fun u hu => dg s u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩)
      (fun u hu => dg T u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩)
      h₀ ((hg s).trans (hg T).symm) h₁
  have F₀ : F t₀ = x := hg t₀
  refine ⟨a, ha, F, F₀, fun T hT =>
    (solution_iff (show t₀ ∈ Ioo a T from ⟨ha, hT⟩)).mpr
    ⟨by rwa [F₀], by rwa [F₀], ?_⟩⟩
  intro s hs
  have hu : s ∈ Ioo a (d T) := ⟨hs.1, hs.2.trans (stop T)⟩
  unfold Evolves at *
  rw [agree T s hu]
  exact (dg T s hu).congr_of_eventuallyEq (eventually_of_mem
    (isOpen_Ioo.mem_nhds hu) (agree T))


end PhyslibElectromagnetism.Curved.Bianchi
