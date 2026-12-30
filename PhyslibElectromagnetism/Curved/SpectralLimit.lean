/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SpectralProfiles
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Strong radial asymptotics of finite-power spectra

Pass from pointwise radial limits to convergence in spectral power.
The integrating factor from WaveLimits controls the travelling
amplitudes uniformly in radius. For packets supported above any
positive cutoff this is an integrable majorant, without any upper
frequency bound. The convergence proved here concerns the radial
spectral data at the two ends.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

open MeasureTheory Multipole Angular GeneralRelativity.Metrics.Spherical

variable {M ω r : ℝ} {l : ℕ} {m n : Mode} {μ : Measure Frequency}

private theorem energy_formula (m n : Mode) (M : ℝ) (hw : 0 < ω) (r : ℝ) :
    ‖radialPorts m n M ω r‖^2 * (2*ω^2) =
      energy m M ω r + energy n M ω r := by
  rw [radialPorts,travelling,pack_sq,← (local_power m n M hw r).1,
    ← (local_power m n M hw r).2,add_comm,power_sum,div_mul_cancel₀ _ (by positivity)]

/-- Bound all travelling amplitudes by the two limiting horizon
amplitudes using the radial energy envelope. -/
theorem radial_bound {A B T R : ℂ} (h : State l M ω m n A B T R)
    (hM : 0 < M) (hw : 0 < ω) (hr : 2*M < r) :
    ‖radialPorts m n M ω r‖^2 ≤ ‖pack T B‖^2 * Real.exp ((eigen l / ω) / (2*M)) := by
  have hc : ContinuousAt (fun s : ℝ => Real.exp ((eigen l/ω)/s)) (2*M) :=
    (continuousAt_const.div continuousAt_id (by positivity : 2*M ≠ 0)).rexp
  have ht := ((radial_limit h.horizon).norm.pow 2).mul
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with s hs hs'
  have h₁ : 1 ≤ Real.exp ((eigen l/ω)/r) := by
    have hp : 0 < r := by linarith
    apply Real.one_le_exp
    unfold eigen
    positivity
  have h₂ := add_le_add (envelope_antitone hM hw h.re hs hr (le_of_lt hs'))
    (envelope_antitone hM hw h.im hs hr (le_of_lt hs'))
  apply le_trans (le_mul_of_one_le_right (sq_nonneg _) h₁)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*ω^2)
  rw [mul_right_comm, energy_formula m n M hw,mul_right_comm _ _ (2*ω^2),
    energy_formula m n M hw]
  simpa only [envelope,← add_mul] using h₂

/-- Directional endpoint for a pair of incident and outgoing spectra. -/
def endpointPair (horizon : Bool) (v w : Ports) :=
  if horizon then pack (w 1) (v 1) else pack (v 0) (w 0)

private theorem ports_sq (v : Ports) :
    ‖v‖^2 = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Complex.normSq_eq_norm_sq]

private theorem endpoint_bound (horizon : Bool) {v w : Ports} (h : ‖w‖ = ‖v‖) :
    ‖endpointPair horizon v w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  have a := ports_sq w
  rw [h] at a
  cases horizon <;> simp only [endpointPair, Bool.false_eq_true, ↓reduceIte,pack_sq] <;>
    linarith [ports_sq v,Complex.normSq_nonneg (v 0),Complex.normSq_nonneg (v 1),
      Complex.normSq_nonneg (w 0),Complex.normSq_nonneg (w 1)]

variable (l : ℕ) (hM : 0 < M)

/-- The selected radial-end filter. -/
def radialEnd (M : ℝ) (horizon : Bool) := if horizon then 𝓝[>] (2*M) else atTop

private theorem exterior_end (M : ℝ) (horizon : Bool) :
    ∀ᶠ r in radialEnd M horizon, 2*M < r := by
  cases horizon
  · exact eventually_gt_atTop _
  · exact self_mem_nhdsWithin

/-- The travelling pair reaches the correct traces at both ends. -/
theorem propagate_limit (w : Frequency) (v : Ports) (horizon : Bool) :
    Tendsto (propagate l hM w v) (radialEnd M horizon)
      (𝓝 (endpointPair horizon v (fibre l hM w v))) := by
  obtain ⟨m,n,h⟩ := fibre_solution l hM w v
  have t : Tendsto (radialPorts m n M w) (radialEnd M horizon)
      (𝓝 (endpointPair horizon v (fibre l hM w v))) := by
    cases horizon
    · exact radial_limit h.state.infinity
    · exact radial_limit h.state.horizon
  apply t.congr'
  filter_upwards [exterior_end M horizon] with r hr
  exact (propagate_eq l hM h hr).symm

private theorem amplitude_bound (w : Frequency) (v : Ports) (hr : 2*M < r) :
    ‖propagate l hM w v r‖^2 ≤
      (2 * ‖v‖^2) * Real.exp ((eigen l / w.val) / (2*M)) := by
  obtain ⟨m,n,h⟩ := fibre_solution l hM w v
  rw [propagate_eq l hM h hr]
  exact (radial_bound h.state hM w.property hr).trans
    (mul_le_mul_of_nonneg_right (endpoint_bound true ((fibre l hM w).norm_map v))
      (Real.exp_pos _).le)

/-- The predicted asymptotic pair, expressed directly in the input
data without picking representatives of the L² output. -/
def predicted (horizon : Bool) (w : Frequency) (v : Ports) :=
  endpointPair horizon v (fibre l hM w v)

private theorem predicted_measurable (a : Spectrum μ) (horizon : Bool) :
    AEStronglyMeasurable (fun w => predicted l hM horizon w (a w)) μ := by
  have he : Continuous (fun p : Ports × Ports => endpointPair horizon p.1 p.2) := by
    cases horizon
    · exact pack_continuous.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).comp continuous_fst).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).comp continuous_snd))
    · exact pack_continuous.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp continuous_snd).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp continuous_fst))
  exact he.comp_aestronglyMeasurable ((Lp.memLp a).aestronglyMeasurable.prodMk
    ((physicalFamily l hM).mem a).aestronglyMeasurable)

/-- Strong radial convergence at the horizon and infinity for any
square-integrable spectrum with a positive lower frequency cutoff.
There is no upper cutoff, regularity or compact-support condition. -/
theorem strong_asymptotics (a : Spectrum μ) (horizon : Bool)
    {b : ℝ} (hb : 0 < b) (ha : ∀ᵐ w : Frequency ∂μ, b ≤ w.val ∨ a w = 0) :
    Tendsto (fun r => ∫ w, ‖propagate l hM w (a w) r - predicted l hM horizon w (a w)‖^2 ∂μ)
      (radialEnd M horizon) (𝓝 0) := by
  let C := Real.exp ((eigen l / b)/(2*M))
  let F (r : ℝ) (w : Frequency) :=
    ‖propagate l hM w (a w) r - predicted l hM horizon w (a w)‖^2
  have hi : Integrable (fun w => ‖a w‖^2) μ := by
    apply MemLp.integrable_norm_pow _ (by norm_num)
    simpa only [Nat.cast_ofNat] using Lp.memLp a
  have hm : ∀ᶠ r in radialEnd M horizon, AEStronglyMeasurable (F r) μ := by
    filter_upwards [exterior_end M horizon] with r hr
    exact ((propagate_measurable l hM a hr).sub
      (predicted_measurable l hM a horizon)).norm.pow 2
  have hbound : ∀ᶠ r in radialEnd M horizon, ∀ᵐ w ∂μ, ‖F r w‖ ≤ (4*C+4)*‖a w‖^2 := by
    filter_upwards [exterior_end M horizon] with r hr
    filter_upwards [ha] with w hw
    have he : ‖propagate l hM w (a w) r‖^2 ≤ (2*‖a w‖^2)*C := by
      apply (amplitude_bound l hM w (a w) hr).trans
      rcases hw with h | h
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by unfold eigen; positivity) hb h) (by positivity)
      · simp [h]
    have hp : ‖predicted l hM horizon w (a w)‖^2 ≤ 2*‖a w‖^2 :=
      endpoint_bound horizon ((fibre l hM w).norm_map _)
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq (u v : Ports) : ‖u-v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans
      nlinarith [sq_nonneg (‖u‖-‖v‖)]
    exact (hsq _ _).trans (by linarith only [he,hp])
  have hl : ∀ᵐ w ∂μ, Tendsto (fun r => F r w) (radialEnd M horizon) (𝓝 0) := by
    apply Eventually.of_forall
    intro w
    have e := ((propagate_limit l hM w (a w) horizon).sub_const
      (predicted l hM horizon w (a w))).norm.pow 2
    simpa only [F,predicted,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using e
  have : (radialEnd M horizon).IsCountablyGenerated := by
    cases horizon <;> simp [radialEnd] <;> infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) _
    hm hbound (hi.const_mul _) hl
  simpa only [integral_zero] using h

end PhyslibElectromagnetism.Curved.SphericalWave
