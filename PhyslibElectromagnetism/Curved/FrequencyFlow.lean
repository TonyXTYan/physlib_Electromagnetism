/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ChannelSpace
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.CompactOpen

/-!
# Frequency dependence of the radial evolution

In compactified radius z the oscillator phase is singular at both
ends. A uniform bound on the drift by the vanishing coupling restores
joint continuity. Compare an exact solution at a nearby frequency
with the fixed solution, using Grönwall on the whole interval. No
measurability hypothesis on the scattering matrix is required.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

/-- Positive angular frequencies in the real-frequency problem. -/
abbrev Frequency := Ioi (0 : ℝ)

/-- Compactified radial interval from the horizon to spatial infinity. -/
abbrev RadialInterval := Icc (0 : ℝ) 1

variable {M : ℝ} (l : ℕ)

private theorem drift_estimate (θ k : ℝ) (x : ℝ × ℝ) :
    ‖drift θ k x‖ ≤ 2*|k| * ‖x‖ := by
  have p : |position θ x| ≤ 2*‖x‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,two_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (le_max_left _ _))
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (le_max_right _ _))
  have a (c : ℝ) (hc : |c| ≤ 1) : |c*k*position θ x| ≤ 2*|k| * ‖x‖ := by
    rw [abs_mul, abs_mul, mul_comm 2, mul_assoc |k| 2]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hc) p (abs_nonneg _) (abs_nonneg _)
  exact max_le (a _ (by rw [abs_neg]; exact Real.abs_sin_le_one θ)) (a _ (Real.abs_cos_le_one θ))

private theorem joint_coupling (hM : 0 < M) :
    Continuous (fun p : Frequency × RadialInterval => coupling l M p.1 p.2) := by
  have hd (z : ℝ) : 0 < 2*M*(1-z)^2 + z^2 := by
    by_cases h : z = 0
    · subst z
      norm_num
      positivity
    · positivity
  unfold coupling
  have hn (w : Frequency) : w.val ≠ 0 := (show 0 < w.val from w.property).ne'
  fun_prop (disch := first | exact fun p => hn p.1 | exact fun p => (pow_pos (hd p.2) 2).ne')

/-- Joint continuity in positive frequency and compactified radius,
evaluated along any fixed continuous comparison curve. -/
theorem joint_generator (hM : 0 < M) (q : C(RadialInterval, ℝ × ℝ)) :
    Continuous (fun p : Frequency × RadialInterval => generator l M p.1 p.2 (q p.2)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := joint_coupling l hM
  have hq := q.continuous.comp (continuous_snd (X := Frequency))
  by_cases h : coupling l M p.1 p.2 = 0
  · have he : generator l M p.1 p.2 (q p.2) = 0 := by simp [generator, drift, h]
    rw [ContinuousAt, he, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => drift_estimate _ _ _)
    have ht := (((continuous_const (y := (2 : ℝ))).mul hc.abs).mul hq.norm).continuousAt (x := p)
    have gt := ht.tendsto
    simp only [Pi.mul_apply,h,abs_zero,mul_zero,zero_mul] at gt
    exact gt
  · have hz : p.2.val ≠ 0 := by intro e; apply h; simp [coupling,e]
    have ht : 1-p.2.val ≠ 0 := by intro e; apply h; simp [coupling,e]
    have hn : Interaction.exterior M p.2 - 2*M ≠ 0 := by
      rw [Interaction.exterior,add_sub_cancel_left]
      exact pow_ne_zero _ (div_ne_zero hz ht)
    have he : ContinuousAt (fun z : Frequency × RadialInterval => Interaction.exterior M z.2) p := by
      unfold Interaction.exterior
      fun_prop
    have hp : ContinuousAt (fun z : Frequency × RadialInterval =>
        phase M z.1 (Interaction.exterior M z.2)) p := by
      unfold phase
      fun_prop (disch := exact hn)
    have hc' := hc.continuousAt (x := p)
    have hq' := hq.continuousAt (x := p)
    unfold generator drift position
    fun_prop

private def coefficientCurve (hM : 0 < M) : C(Frequency,C(RadialInterval, ℝ)) :=
  (⟨_, joint_coupling l hM⟩ : C(Frequency × RadialInterval, ℝ)).curry

private def comparison (hM : 0 < M) (q : C(RadialInterval, ℝ × ℝ)) :
    C(Frequency, C(RadialInterval, ℝ × ℝ)) :=
  (⟨_, joint_generator l hM q⟩ : C(Frequency × RadialInterval, ℝ × ℝ)).curry

private theorem uniform_lipschitz (hM : 0 < M) (ω : Frequency) :
    ∃ K : ℝ≥0, ∀ᶠ w : Frequency in 𝓝 ω,
      ∀ z ∈ Ico (0:ℝ) 1, LipschitzWith K (generator l M w z) := by
  let c := coefficientCurve l hM
  refine ⟨⟨2*(‖c ω‖+1), by positivity⟩, ?_⟩
  have hn : ∀ᶠ w in 𝓝 ω, ‖c w‖ < ‖c ω‖ + 1 :=
    c.continuous.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hn] with w hw
  intro z hz
  have h : |coupling l M w z| ≤ ‖c ω‖+1 :=
    ((c w).norm_coe_le_norm ⟨z,Ico_subset_Icc_self hz⟩).trans hw.le
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e : generator l M w z x - generator l M w z y = generator l M w z (x-y) := by
    ext <;> simp only [generator,drift,position,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [dist_eq_norm,dist_eq_norm,e]
  exact (drift_estimate _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _))

/-- Continuous dependence at every compactified radius, in particular
at infinity. This works for any representatives satisfying the original
trajectory equation. -/
theorem continuous_trajectory (hM : 0 < M) {x : ℝ × ℝ} {q : Frequency → ℝ → ℝ × ℝ}
    (hq : ∀ w : Frequency, trajectory l M w x (q w)) {z : ℝ} (hz : z ∈ RadialInterval) :
    Continuous (fun w => q w z) := by
  have hc (w : Frequency) : ContinuousOn (q w) RadialInterval :=
    fun t ht => ((hq w).2 t ht).continuousAt.continuousWithinAt
  refine continuous_iff_continuousAt.mpr fun ω => ?_
  let u : C(RadialInterval, ℝ × ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp (hc ω)⟩
  let F := comparison l hM u
  obtain ⟨K,hK⟩ := uniform_lipschitz l hM ω
  have b : ∀ᶠ w in 𝓝 ω, dist (q w z) (q ω z) ≤
      gronwallBound 0 K (dist (F ω) (F w)) (z-0) := by
    filter_upwards [hK] with w hw
    have d (v : Frequency) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :=
      ((hq v).2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt (s := Ici t)
    have e (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
        dist (generator l M ω t (q ω t)) (generator l M w t (q ω t)) ≤ dist (F ω) (F w) :=
      ContinuousMap.dist_apply_le_dist (f := F ω) (g := F w) ⟨t,Ico_subset_Icc_self ht⟩
    have hg := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ)
      (δ := 0) (εf := 0) (fun t ht => (hw t ht).lipschitzOnWith) (hc w)
      (d w) (fun _ _ => by simp) (fun _ _ => trivial) (hc ω) (d ω) e
      (fun _ _ => trivial) (by rw [(hq w).1,(hq ω).1,dist_self]) z hz
    rwa [zero_add] at hg
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) b
  have ht := (gronwallBound_continuous_ε 0 K (z-0)).comp
    ((continuous_const (y := F ω)).dist F.continuous)
  have hh := ht.tendsto ω
  simp only [Function.comp_apply,dist_self,gronwallBound_ε0_δ0] at hh
  exact hh

end PhyslibElectromagnetism.Curved.SphericalWave
