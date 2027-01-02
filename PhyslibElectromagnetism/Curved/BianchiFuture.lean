/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.BianchiContinuation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Global future flow and continuous dependence

The physical expanding constraint surface is invariant. Uniqueness
gives the composition law and independence from choices of local
extension. On every bounded set of data the global flow is Lipschitz
in the initial state, uniformly on any bounded future interval. The
constants may depend on the interval and the data bound.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ a b t t₀ T : ℝ} {f : ℝ → State} {x : State}

/-- Physical expanding initial data on the Hamiltonian constraint surface. -/
def expandingData : Set State := {x | Physical x ∧ constraint x = 0 ∧ 0 < theta x}

/-- A family of global classical solutions, one per expanding initial state. -/
structure Future (γ t₀ : ℝ) where
  run : State → ℝ → State
  initial : ∀ x ∈ expandingData, run x t₀ = x
  solves : ∀ x ∈ expandingData, ∃ a < t₀, ∀ T > t₀, Solution γ (run x) a T

/-- Nonnegative pressure suffices for existence of a global future flow. -/
theorem future_exists (hγ : 1 ≤ γ) (t₀ : ℝ) : Nonempty (Future γ t₀) := by
  have h (x : State) : ∃ f : ℝ → State, f t₀ = x ∧
      (x ∈ expandingData → ∃ a < t₀, ∀ T > t₀, Solution γ f a T) := by
    by_cases hx : x ∈ expandingData
    · obtain ⟨a, ha, f, hf, hs⟩ := future hγ hx.1 hx.2.1 hx.2.2 t₀
      exact ⟨f, hf, fun _ => ⟨a, ha, hs⟩⟩
    · exact ⟨fun _ => x, rfl, fun h => False.elim (hx h)⟩
  exact ⟨⟨fun x => (h x).choose, fun x _ => (h x).choose_spec.1,
    fun x => (h x).choose_spec.2⟩⟩

/-- The global flow retains the expanding physical constraint surface. -/
theorem Future.invariant (F : Future γ t₀) (hx : x ∈ expandingData) (ht : t₀ ≤ t) :
    F.run x t ∈ expandingData := by
  obtain ⟨a, ha, hs⟩ := F.solves x hx
  have h := hs (t+1) (by linarith)
  have hi : t ∈ Ioo a (t+1) := ⟨ha.trans_le ht, by linarith⟩
  have he : 0 < theta (F.run x t₀) := by rw [F.initial x hx]; exact hx.2.2
  exact ⟨h.positive _ hi, ((solution_iff hi).mp h).2.1,
    h.expanding ⟨ha, by linarith⟩ he hi⟩

/-- The initial slice and every later slice have a full derivative. -/
theorem Future.evolves (F : Future γ t₀) (hx : x ∈ expandingData) (ht : t₀ ≤ t) :
    Evolves γ (F.run x) t := by
  obtain ⟨a, ha, hs⟩ := F.solves x hx
  have hi : t ∈ Ioo a (t+1) := ⟨ha.trans_le ht, by linarith⟩
  exact ((solution_iff hi).mp (hs (t+1) (by linarith))).2.2 t hi

/-- A classical solution with these data necessarily agrees with the
global evolution while they coexist. -/
theorem Future.agrees (F : Future γ t₀) (hx : x ∈ expandingData)
    (h : Solution γ f a b) (h₀ : t₀ ∈ Ioo a b) (he : f t₀ = x)
    (ht : t ∈ Ioo a b) (hle : t₀ ≤ t) : F.run x t = f t := by
  obtain ⟨c, hc, hs⟩ := F.solves x hx
  have h₁ : t₀ ∈ Ioo c b := ⟨hc, h₀.2⟩
  have h₂ : t₀ ∈ Ioo (max c a) b := ⟨max_lt hc h₀.1, h₀.2⟩
  exact unique (γ := γ)
    (fun s hu => ((solution_iff h₁).mp (hs b h₀.2)).2.2 s
      ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩)
    (fun s hu => ((solution_iff h₀).mp h).2.2 s ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩)
    h₂ ((F.initial x hx).trans he.symm) ⟨h₂.1.trans_le hle, ht.2⟩

/-- The semigroup law in elapsed proper time. -/
theorem Future.compose (F : Future γ t₀) (hx : x ∈ expandingData)
    {s : ℝ} (hs : 0 ≤ s) (ht : t₀ ≤ t) :
    F.run (F.run x (t₀+s)) t = F.run x (t+s) := by
  obtain ⟨a, ha, h⟩ := F.solves x hx
  have hi : t₀+s ∈ Ioo a (t+s+1) := by constructor <;> linarith
  obtain ⟨hp, hc, hf⟩ := (solution_iff hi).mp (h (t+s+1) (by linarith))
  have h₀ : t₀ ∈ Ioo a (t+1) := ⟨ha, by linarith⟩
  have hg : Solution γ (fun u => F.run x (u+s)) a (t+1) := by
    refine (solution_iff h₀).mpr ⟨hp, hc, fun u hu => ?_⟩
    exact HasDerivAt.comp_add_const u s (hf (u+s) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  exact F.agrees (F.invariant hx (le_add_of_nonneg_right hs)) hg h₀ rfl
    ⟨ha.trans_le ht, by linarith⟩ ht

/-- Uniform Lipschitz dependence on the initial state over a finite time
interval. The radius R may be arbitrarily large. -/
theorem Future.stability (F : Future γ t₀) (hγ : 1 ≤ γ) (R T : ℝ) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc t₀ T, LipschitzOnWith C (fun x => F.run x t)
      (expandingData ∩ closedBall 0 R) := by
  have hcont : Continuous (fun y => boundAt y (T-t₀)) := by
    unfold boundAt theta
    fun_prop
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : State) R).exists_bound_of_continuousOn
    hcont.continuousOn
  have hball (x) (hx : x ∈ expandingData ∩ closedBall 0 R)
      (s) (hsi : s ∈ Ico t₀ T) : F.run x s ∈ closedBall 0 D := by
    obtain ⟨a, ha, h⟩ := F.solves x hx.1
    have hi : t₀ ∈ Ioo a T := ⟨ha, hsi.1.trans_lt hsi.2⟩
    have he : 0 < theta (F.run x t₀) := by rw [F.initial _ hx.1]; exact hx.1.2.2
    have hB := (h T hi.2).bound hγ hi he ⟨ha.trans_le hsi.1, hsi.2⟩ hsi.1 hsi.2.le
    rw [F.initial _ hx.1] at hB
    rw [mem_closedBall, dist_zero_right]
    exact hB.trans ((le_abs_self _).trans (by simpa using hD x hx.2))
  obtain ⟨K, hK⟩ := (smooth γ).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : State) D) (isCompact_closedBall _ _)
  refine ⟨⟨Real.exp (K * (T-t₀)), Real.exp_nonneg _⟩, fun t ht =>
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  have hd : dist (F.run x t₀) (F.run y t₀) ≤ dist x y := by
    rw [F.initial _ hx.1, F.initial _ hy.1]
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => rhs γ)
    (s := fun _ => closedBall 0 D) (a := t₀) (b := T)
    (fun _ _ => hK)
    (fun s hs => (F.evolves hx.1 hs.1).cont.continuousWithinAt)
    (fun s hs => HasDerivAt.hasDerivWithinAt (F.evolves hx.1 hs.1)) (hball x hx)
    (fun s hs => (F.evolves hy.1 hs.1).cont.continuousWithinAt)
    (fun s hs => HasDerivAt.hasDerivWithinAt (F.evolves hy.1 hs.1)) (hball y hy)
    hd t ht
  rw [mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) K.2))
    dist_nonneg)

/-- Joint continuity in data and time over bounded sets and finite horizons. -/
theorem Future.joint (F : Future γ t₀) (hγ : 1 ≤ γ) (R T : ℝ) :
    ContinuousOn (Function.uncurry F.run)
      ((expandingData ∩ closedBall 0 R) ×ˢ Icc t₀ T) := by
  obtain ⟨C, hC⟩ := F.stability hγ R T
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C _ hC
  exact fun _ hx _ ht => (F.evolves hx.1 ht.1).cont.continuousWithinAt


end PhyslibElectromagnetism.Curved.Bianchi
