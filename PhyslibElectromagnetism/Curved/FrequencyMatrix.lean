/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.FrequencyFlow
import Mathlib.Tactic.FinCases

/-!
# Continuous scattering matrix on the positive frequency axis

Build the same two horizon-normalised radial solutions at every
frequency. Both transfer columns are continuous by the comparison
estimate. The Wronskian prevents the denominator of the scattering
matrix from vanishing. Both variable-frequency port maps, forward
and inverse, are jointly continuous in frequency and data.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

variable {M : ℝ} (l : ℕ) (hM : 0 < M)

/-- Compact radial solution for a fixed pair of initial coefficients. -/
def flow (w : Frequency) (x : ℝ × ℝ) :=
  Classical.choose (trajectory_exists hM l w x)

/-- The normalisation and differential equation of the chosen flow. -/
theorem flow_spec (w : Frequency) (x : ℝ × ℝ) :
    trajectory l M w x (flow l hM w x) :=
  Classical.choose_spec (trajectory_exists hM l w x)

/-- Evaluation of the transfer at any fixed compact radius is
continuous on the whole positive frequency axis. -/
theorem flow_continuous (x : ℝ × ℝ) {z : ℝ} (hz : z ∈ RadialInterval) :
    Continuous (fun w => flow l hM w x z) :=
  continuous_trajectory l hM (fun w => flow_spec l hM w x) hz

/-- A transfer frame obtained by evolving the two canonical initial
data on the compact radial interval. -/
def frequencyFrame (w : Frequency) : Frame l M w :=
  let p := flow l hM w (1,0)
  let q := flow l hM w (0,1)
  let hp := flow_spec l hM w (1,0)
  let hq := flow_spec l hM w (0,1)
  ⟨mode M w 0 p, mode M w 0 q, p 1, q 1,
    hp.solves hM w.property 0, hq.solves hM w.property 0,
    hp.horizon hM w.property 0, hq.horizon hM w.property 0,
    hp.infinity hM w.property 0, hq.infinity hM w.property 0⟩

/-- Scattering at a single frequency, normalised by the radial Wronskian. -/
def fibre (w : Frequency) : Ports ≃ₗᵢ[ℂ] Ports :=
  block (frequencyFrame l hM w) hM

private theorem complex_mk {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a,g a⟩ : ℂ)) := by
  have e : (fun a => (⟨f a,g a⟩ : ℂ)) = fun a => (f a : ℂ) + g a * Complex.I :=
    funext fun a => (Complex.re_add_im ⟨f a,g a⟩).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- Continuity of the two complex transfer coefficients. -/
theorem transfer_continuous :
    Continuous (fun w => (frequencyFrame l hM w).alpha) ∧
    Continuous (fun w => (frequencyFrame l hM w).beta) := by
  have a : Continuous (fun w => (frequencyFrame l hM w).u) :=
    flow_continuous l hM (1,0) ⟨zero_le_one,le_rfl⟩
  have b : Continuous (fun w => (frequencyFrame l hM w).v) :=
    flow_continuous l hM (0,1) ⟨zero_le_one,le_rfl⟩
  unfold Frame.alpha Frame.beta
  exact ⟨complex_mk ((a.fst.add b.snd).div_const _) ((a.snd.sub b.fst).div_const _),
    complex_mk ((a.fst.sub b.snd).div_const _) ((a.snd.add b.fst).div_const _)⟩

private theorem ports_continuous {α : Type} [TopologicalSpace α] {f : α → Ports}
    (a : Continuous (fun x => f x 0)) (b : Continuous (fun x => f x 1)) : Continuous f := by
  have h : Continuous (fun x => (f x).ofLp) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact a
    · exact b
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp h

/-- Joint continuity of the physical scattering operator. -/
theorem fibre_continuous :
    Continuous (fun p : Frequency × Ports => fibre l hM p.1 p.2) := by
  obtain ⟨ha,hb⟩ := transfer_continuous l hM
  have h (w : Frequency) := (frequencyFrame l hM w).alpha_ne hM
  have t : Continuous (fun w => (frequencyFrame l hM w).transmission) :=
    continuous_const.div ha h
  have r : Continuous (fun w => (frequencyFrame l hM w).infinityReflection) :=
    (Complex.continuous_conj.comp hb).div ha h
  have u : Continuous (fun w => (frequencyFrame l hM w).horizonReflection) :=
    hb.neg.div ha h
  have d (i : Fin 2) : Continuous (fun p : Frequency × Ports => p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_snd
  exact ports_continuous
    (((r.comp continuous_fst).mul (d 0)).add ((t.comp continuous_fst).mul (d 1)))
    (((t.comp continuous_fst).mul (d 0)).add ((u.comp continuous_fst).mul (d 1)))

/-- Time reversal gives joint continuity of the inverse with the same
Wronskian normalisation. -/
theorem inverse_continuous :
    Continuous (fun p : Frequency × Ports => (fibre l hM p.1).symm p.2) := by
  have h : Continuous reverse := ports_continuous
    (Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0))
    (Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1))
  exact h.comp ((fibre_continuous l hM).comp
    (continuous_fst.prodMk (h.comp continuous_snd)))

/-- The continuous family and the channel operator built by the
discrete theory agree, independently of the choice of frame. -/
theorem Channel.operator_fibre (c : Channel) (hM : 0 < M) :
    c.operator hM = fibre c.degree hM ⟨c.frequency,c.positive⟩ := by
  apply LinearIsometryEquiv.ext
  intro v
  let w : Frequency := ⟨c.frequency,c.positive⟩
  let P := frequencyFrame c.degree hM w
  obtain ⟨p,q,h⟩ := P.construct hM w.property (v 0) (v 1)
  have e := c.traces hM (v := v) h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact e.1
  · exact e.2

end PhyslibElectromagnetism.Curved.SphericalWave
