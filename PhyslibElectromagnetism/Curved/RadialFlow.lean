/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Global propagation across a compact radial interval

Mathlib's local Picard theorem applies on a fixed step independent of
the initial state for a uniformly Lipschitz homogeneous field. We join
finitely many such steps including the derivatives at the common ends.
The parameter describes a compactified exterior radius, with the horizon
at zero and spatial infinity at one.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadialFlow
open Set Filter Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ → E → E} {K : ℝ≥0}

private theorem step (hl : ∀ t, LipschitzWith K (F t))
    (hc : ∀ x, Continuous (fun t => F t x)) (hz : ∀ t, F t 0 = 0)
    {d : ℝ} (hd : 0 < d) (hd' : (K:ℝ) * (4*d) ≤ (1:ℝ)) (t : ℝ) (x : E) :
    ∃ f : ℝ → E, f t = x ∧ ∀ s ∈ Icc t (t+d), HasDerivAt f (F s (f s)) s := by
  let a : ℝ≥0 := ‖x‖₊
  let t₀ : Icc (t-2*d) (t+2*d) := ⟨t, by constructor <;> linarith⟩
  have hp : IsPicardLindelof F t₀ x a 0 (K * (a+a)) K := by
    refine ⟨fun s _ => (hl s).lipschitzOnWith, fun y _ => (hc y).continuousOn, ?_, ?_⟩
    · intro s _ y hy
      have b := (hl s).dist_le_mul y 0
      rw [hz, dist_zero_right, dist_zero_right] at b
      apply b.trans
      rw [NNReal.coe_mul, NNReal.coe_add]
      apply mul_le_mul_of_nonneg_left _ K.2
      rw [mem_closedBall_iff_norm] at hy
      change ‖y‖ ≤ ‖x‖ + ‖x‖
      simpa [a] using (norm_add_le (y - x) x).trans (add_le_add_left hy ‖x‖)
    · change ↑(K * (a+a)) * max (t+2*d-t) (t-(t-2*d)) ≤ (a:ℝ) - 0
      rw [show t+2*d-t = 2*d by ring, show t-(t-2*d) = 2*d by ring, max_self]
      rw [NNReal.coe_mul, NNReal.coe_add, sub_zero]
      -- The step bound accounts for the displaced ball as well as its radius.
      rw [show (K:ℝ) * (↑a+↑a) * (2*d) = (↑K * (4*d)) * (a:ℝ) by ring]
      exact mul_le_of_le_one_left (by positivity) hd'
  obtain ⟨f, h, df⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f, h, fun s hs => ?_⟩
  have l : t-2*d < s := by linarith [hs.1]
  have r : s < t+2*d := by linarith [hs.2]
  exact (df s ⟨l.le, r.le⟩).hasDerivAt (Icc_mem_nhds l r)

omit [CompleteSpace E] in
private theorem join {a b : ℝ} (ha : 0 ≤ a)
    {f g : ℝ → E} (hf : ∀ s ∈ Icc 0 a, HasDerivAt f (F s (f s)) s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (F s (g s)) s) (he : g a = f a) :
    ∃ u : ℝ → E, u 0 = f 0 ∧ ∀ s ∈ Icc 0 b, HasDerivAt u (F s (u s)) s := by
  let u (s : ℝ) := if s ≤ a then f s else g s
  have l : EqOn u f (Iic a) := fun _ hs => ite_eq_left hs
  have r : EqOn u g (Ici a) := by
    intro s hs
    rcases (show a ≤ s from hs).eq_or_lt with e | e
    · subst s
      simp [u, he]
    · exact ite_eq_right e.not_ge
  refine ⟨u, l ha, fun s hs => ?_⟩
  rcases lt_trichotomy s a with e | e | e
  · rw [l e.le]
    exact (hf s ⟨hs.1, e.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (Iic_mem_nhds e) fun _ ht => l ht)
  · subst s
    have dl : HasDerivWithinAt u (F a (u a)) (Iic a) a := by
      rw [l le_rfl]
      exact (hf a ⟨ha, le_rfl⟩).hasDerivWithinAt.congr_of_mem l le_rfl
    have dr : HasDerivWithinAt u (F a (u a)) (Ici a) a := by
      rw [r le_rfl]
      exact (hg a ⟨le_rfl, hs.2⟩).hasDerivWithinAt.congr_of_mem r le_rfl
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using dl.union dr
  · rw [r e.le]
    exact (hg s ⟨e.le, hs.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ici_mem_nhds e) fun _ ht => r ht)

/-- Existence across the whole compact interval, without a smallness
assumption on the Lipschitz bound or on the initial data. -/
theorem exists_curve (hl : ∀ t, LipschitzWith K (F t))
    (hc : ∀ x, Continuous (fun t => F t x)) (hz : ∀ t, F t 0 = 0) (x : E) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (F s (f s)) s := by
  let d : ℝ := 1 / (4 * (K+1:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hkd : (K:ℝ) * (4*d) ≤ 1 := by
    unfold d
    field_simp
    linarith
  have h (n : ℕ) : ∃ f : ℝ → E, f 0 = x ∧
      ∀ s ∈ Icc 0 (n*d), HasDerivAt f (F s (f s)) s := by
    induction n with
    | zero =>
      obtain ⟨f, hf, df⟩ := step hl hc hz hd hkd 0 x
      refine ⟨f, hf, fun s hs => df s ⟨hs.1, ?_⟩⟩
      simpa using hs.2.trans (by simp [hd.le] : (↑(0:ℕ):ℝ)*d ≤ 0+d)
    | succ n ih =>
      obtain ⟨f, hf, df⟩ := ih
      obtain ⟨g, hg, dg⟩ := step hl hc hz hd hkd (n*d) (f (n*d))
      obtain ⟨u, hu, du⟩ := join (by positivity) df dg hg
      exact ⟨u, hu.trans hf, by simpa [add_mul] using du⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1/d)
  obtain ⟨f, hf, df⟩ := h n
  exact ⟨f, hf, fun s hs => df s ⟨hs.1, hs.2.trans ((div_lt_iff₀ hd).mp hn).le⟩⟩

end PhyslibElectromagnetism.Curved.RadialFlow
