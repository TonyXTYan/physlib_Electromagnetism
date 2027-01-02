/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ChordModes
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of Legendre reconstruction at the pole

For a C² profile in chordal distance s, integrate the partial
Dirichlet kernel by parts once. The residual is tested against a
pair of neighbouring Legendre polynomials. Off a small cap the
difference identity yields a bound proportional to 1/(ℓ+1).
The cap itself is controlled uniformly by its length in s.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Chord
open Filter Set MeasureTheory
open scoped Topology

variable {F : ℝ → ℝ} {a : ℝ}

private def pair (l : ℕ) (s : ℝ) := P l s + P (l+1) s

private def diff (l : ℕ) (s : ℝ) := P (l+1) s - P l s

private theorem cont_pair (l : ℕ) : Continuous (pair l) :=
  (continuous_P l).add (continuous_P _)

private theorem diff_bound (l : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) : ‖diff l s‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [bound l hs, bound (l+1) hs] :
    ‖P (l+1) s‖ + ‖P l s‖ ≤ 2)

private theorem outer (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hb : a ≤ 2) :
    Tendsto (fun l => ∫ s in a..2, F s * pair l s) atTop (𝓝 0) := by
  let R (s : ℝ) := -(1+z s) * F s
  let Y (s : ℝ) := R s / s
  let Z (s : ℝ) := (deriv R s * s - R s * 1) / s^2
  have hr : ContDiff ℝ 1 R :=
    (contDiff_const.add (contDiff_const.sub ((contDiff_id.pow 2).div_const 2))).neg.mul hF
  have hz : ContinuousOn Z (Icc a 2) :=
    (((hr.continuous_deriv le_rfl).mul continuous_id).sub
      (hr.continuous.mul continuous_const)).continuousOn.div
        (continuous_id.pow 2).continuousOn
        (fun _ hx => pow_ne_zero 2 (ha.trans_le hx.1).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hd (l : ℕ) (s : ℝ) (hs : s ∈ Icc a 2) :
      HasDerivAt (fun t => Y t * diff l t)
        (Z s * diff l s + ((l:ℝ)+1) * (F s * pair l s)) s := by
    have hs0 := (ha.trans_le hs.1).ne'
    have hy : HasDerivAt Y (Z s) s :=
      ((hr.differentiable (by simp) s).hasDerivAt).fun_div (hasDerivAt_id' s) hs0
    obtain ⟨h₁,h₂⟩ := difference_deriv l s
    apply (hy.fun_mul h₁).congr_deriv
    unfold pair Y R diff
    rw [show -(1+z s) * F s / s * (-s *
        (Angular.D (l+1) 1 (z s) - Angular.D l 1 (z s))) =
        F s * ((1+z s) * (Angular.D (l+1) 1 (z s) - Angular.D l 1 (z s))) by field_simp]
    rw [h₂]
    ring
  let B₀ := ‖Y 2‖ * 2 + ‖Y a‖ * 2 + B * 2 * |2-a|
  have he (l : ℕ) : ‖∫ s in a..2, F s * pair l s‖ ≤ B₀ / ((l:ℝ)+1) := by
    have hi : IntervalIntegrable (fun s => Z s * diff l s) volume a 2 :=
      (hz.mul ((continuous_P _).sub (continuous_P _)).continuousOn).intervalIntegrable_of_Icc hb
    have hj : IntervalIntegrable (fun s => ((l:ℝ)+1)*(F s * pair l s)) volume a 2 :=
      (continuous_const.mul (hF.continuous.mul (cont_pair l))).intervalIntegrable _ _
    have heq (s : ℝ) (hs : s ∈ uIcc a 2) := hd l s (by rwa [uIcc_of_le hb] at hs)
    have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt heq (hi.add hj)
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul] at hg
    have hp : 0 < (l:ℝ)+1 := by positivity
    rw [le_div_iff₀ hp, mul_comm, ← Real.norm_of_nonneg hp.le, ← norm_mul,
      show ((l:ℝ)+1)*(∫ s in a..2, F s * pair l s) = Y 2 * diff l 2 - Y a * diff l a -
        (∫ s in a..2, Z s * diff l s) by linarith]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (diff_bound _ ⟨by norm_num,le_rfl⟩) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (diff_bound _ ⟨ha.le,hb⟩) (norm_nonneg _))
    · apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le hb] at hs
      rw [norm_mul]
      exact mul_le_mul (hB _ ⟨hs.1.le,hs.2⟩)
        (diff_bound l ⟨ha.le.trans hs.1.le,hs.2⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hB _ ⟨hs.1.le,hs.2⟩))
  have ht : Tendsto (fun l : ℕ => B₀ / ((l:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact squeeze_zero_norm he ht

private theorem residual (hF : ContDiff ℝ 1 F) :
    Tendsto (fun l => ∫ s in (0 : ℝ)..2, F s * pair l s) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha,hb⟩ := exists_between (show 0 < min (2:ℝ) (ε / (4*B+1)) by positivity)
  have ha₂ := (lt_min_iff.mp hb).1.le
  have hεa : B*2*a < ε/2 := by
    have hw := (lt_div_iff₀ (by positivity : 0 < 4*B+1)).mp (lt_min_iff.mp hb).2
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (outer hF ha ha₂) (ε/2) (by positivity)] with l hl
  have hc := hF.continuous.mul (cont_pair l)
  have hp : ‖∫ s in (0:ℝ)..a, F s * pair l s‖ ≤ B*2*a := by
    have he (s : ℝ) (hs : s ∈ uIoc 0 a) : ‖F s * pair l s‖ ≤ B*2 := by
      rw [uIoc_of_le ha.le] at hs
      have ht : s ∈ Icc (0:ℝ) 2 := ⟨hs.1.le,hs.2.trans ha₂⟩
      rw [norm_mul]
      apply mul_le_mul (hB _ ht) _ (norm_nonneg _) hn
      exact (norm_add_le _ _).trans (by linarith [bound l ht, bound (l+1) ht] :
        ‖P l s‖ + ‖P (l+1) s‖ ≤ 2)
    simpa [abs_of_pos ha] using intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [dist_zero_right] at hl ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun s => F s * pair l s) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 2)]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)


private theorem partial_sum (hF : ContDiff ℝ 2 F) (l : ℕ) :
    (∑ k ∈ Finset.range (l+1), mode (fun s => s * F s) k) =
      F 0 + (∫ s in (0:ℝ)..2, deriv F s * pair l s) / 2 := by
  let f (k : ℕ) (s : ℝ) := (2*(k:ℝ)+1)/2 * (P k s * (s * F s))
  let m := Finset.range (l+1)
  have hc (k : ℕ) : Continuous (f k) :=
    continuous_const.mul ((continuous_P k).mul (continuous_id.mul hF.continuous))
  have hs : Continuous (fun s => ∑ k ∈ m, f k s) := continuous_finsetSum _ (fun k _ => hc k)
  have he (s : ℝ) : HasDerivAt (fun t => F t * pair l t)
      (deriv F s * pair l s - 2 * ∑ k ∈ m, f k s) s := by
    apply (((hF.differentiable (by decide) s).hasDerivAt).fun_mul
      (dirichlet_deriv l s)).congr_deriv
    unfold pair f m
    rw [sub_eq_add_neg]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi : IntervalIntegrable (fun s => deriv F s * pair l s) volume 0 2 :=
    ((hF.continuous_deriv (by decide)).mul (cont_pair l)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s => 2 * ∑ k ∈ m, f k s) volume 0 2 :=
    (continuous_const.mul hs).intervalIntegrable _ _
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (hi.sub hj)
  have hmode (k : ℕ) : (∫ s in (0:ℝ)..2, f k s) = mode (fun s => s * F s) k :=
    intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := f) (fun k _ => (hc k).intervalIntegrable _ _),
    show pair l 2 = 0 from (ends l).2,
    show pair l 0 = 2 by unfold pair; rw [(ends l).1,(ends (l+1)).1]; norm_num] at e
  simp_rw [hmode] at e
  unfold m at e
  linarith

/-- At the north pole the natural degree-ordered Legendre sum of a
C² chordal profile converges to the value at s = 0. No convergence
of a formal series or extra condition on odd derivatives is required. -/
theorem reconstruct (hF : ContDiff ℝ 2 F) :
    Tendsto (fun l => ∑ k ∈ Finset.range (l+1), mode (fun s => s * F s) k)
      atTop (𝓝 (F 0)) := by
  have hd : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have ht := ((residual hd).div_const 2).const_add (F 0)
  rw [zero_div, add_zero] at ht
  exact ht.congr (fun l => (partial_sum hF l).symm)

end PhyslibElectromagnetism.Curved.Chord
