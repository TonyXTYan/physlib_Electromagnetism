/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.BianchiSolution
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Expansion and continuation bounds

For nonnegative gas pressure, Raychaudhuri gives a decreasing expansion.
The constraint excludes a change of sign. Thus on the expanding branch
the initial expansion controls both Hubble rates, both energy densities
and the magnetic field. The two scale factors then satisfy a Grönwall
bound on each finite future interval.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ t a b t₀ T : ℝ} {f : ℝ → State} {x : State}

/-- The Hamiltonian constraint written as a sum of nonnegative terms. -/
theorem theta_sq (hc : constraint x = 0) :
    theta x ^ 2 = 2 * x 2 ^ 2 + x 3 ^ 2 + 16 * Real.pi * energy x + 2 * x 6 ^ 2 := by
  unfold constraint at hc
  unfold theta
  linarith

/-- Raychaudhuri equation with the gas and magnetic contributions separate. -/
theorem raychaudhuri (h : Evolves γ f t) (hc : constraint (f t) = 0) :
    HasDerivAt (fun s => theta (f s))
      (-(2 * f t 2 ^ 2 + f t 3 ^ 2 + 4 * Real.pi *
        (energy (f t) + 3 * pressure γ (f t)) + f t 6 ^ 2)) t := by
  obtain ⟨_, _, hH, hK, _⟩ := evolves_iff.mp h
  convert (hH.const_mul 2).fun_add hK using 1
  · rfl
  unfold constraint at hc
  unfold dk dh
  linarith

/-- A solution cannot cease expanding on its interval of regularity. -/
theorem Solution.expanding (h : Solution γ f a b) (h₀ : t₀ ∈ Ioo a b)
    (he : 0 < theta (f t₀)) (ht : t ∈ Ioo a b) : 0 < theta (f t) := by
  have hc : ContinuousOn (fun s => theta (f s)) (Ioo a b) := by
    intro s hs
    obtain ⟨_, hC, hf⟩ := (solution_iff hs).mp h
    exact (raychaudhuri (hf s hs) hC).continuousAt.continuousWithinAt
  by_contra! hz
  obtain ⟨u, hu, hzero⟩ := isPreconnected_Ioo.intermediate_value ht h₀ hc ⟨hz, he.le⟩
  have hsq := theta_sq ((solution_iff hu).mp h).2.1
  have hp := h.positive _ hu
  have hE : 0 < energy (f u) := add_pos hp.2.2.1 hp.2.2.2
  have hpos : 0 < theta (f u) ^ 2 := by rw [hsq]; positivity
  change theta (f u) = 0 at hzero
  simp [hzero] at hpos

/-- Expansion is nonincreasing in proper time for γ ≥ 1. -/
theorem Solution.antitone (h : Solution γ f a b) (hγ : 1 ≤ γ) :
    AntitoneOn (fun s => theta (f s)) (Ioo a b) := by
  have hr (s : ℝ) (hs : s ∈ Ioo a b) :=
    raychaudhuri (((solution_iff hs).mp h).2.2 s hs) ((solution_iff hs).mp h).2.1
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    (fun s hs => (hr s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hr s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have hp := h.positive s (interior_subset hs)
  have hE : 0 < energy (f s) := add_pos hp.2.2.1 hp.2.2.2
  have hP : 0 ≤ pressure γ (f s) := mul_nonneg (sub_nonneg.mpr hγ) hp.2.2.2.le
  rw [(hr s (interior_subset hs)).deriv]
  exact neg_nonpos.mpr (by positivity)

/-- Algebraic control of the dynamic variables in terms of the expansion. -/
theorem control (hp : Physical x) (hc : constraint x = 0) (he : 0 < theta x) :
    |x 2| ≤ theta x ∧ |x 3| ≤ theta x ∧ |x 6| ≤ theta x ∧
    x 4 ≤ theta x ^ 2 ∧ x 5 ≤ theta x ^ 2 := by
  have hE : 0 < energy x := add_pos hp.2.2.1 hp.2.2.2
  have hh : energy x ≤ 16 * Real.pi * energy x :=
    le_mul_of_one_le_left hE.le (by linarith [Real.two_le_pi])
  have h₁ := theta_sq hc
  have h₂ := sq_nonneg (x 2)
  have h₃ := sq_nonneg (x 3)
  have h₆ := sq_nonneg (x 6)
  refine ⟨abs_le_of_sq_le_sq (by linarith) he.le, abs_le_of_sq_le_sq (by linarith) he.le,
    abs_le_of_sq_le_sq (by linarith) he.le, ?_, ?_⟩
  · exact le_trans (show x 4 ≤ energy x from le_add_of_nonneg_right hp.2.2.2.le) (by linarith)
  · exact le_trans (show x 5 ≤ energy x from le_add_of_nonneg_left hp.2.2.1.le) (by linarith)

private theorem scale_bound {A H : ℝ → ℝ} {K : ℝ} (ht : t₀ ≤ t) (hT : t ≤ T)
    (hK : 0 ≤ K) (hA : ∀ s ∈ Icc t₀ t, HasDerivAt A (H s * A s) s)
    (hH : ∀ s ∈ Icc t₀ t, |H s| ≤ K) :
    ‖A t‖ ≤ ‖A t₀‖ * Real.exp (K * (T - t₀)) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0)
    (f' := fun s => H s * A s)
    (fun s hs => (hA s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hA s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (le_refl ‖A t₀‖) (fun s hs => by
      rw [norm_mul, add_zero, Real.norm_eq_abs (H s)]
      exact mul_le_mul_of_nonneg_right (hH s (Ico_subset_Icc_self hs)) (norm_nonneg _))
    t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hK)) (norm_nonneg _))

/-- Uniform norm bound in terms of the initial state and elapsed time. -/
def boundAt (x : State) (L : ℝ) :=
  (x 0 + x 1) * Real.exp (theta x * L) + theta x + theta x ^ 2

/-- No component can blow up at finite future proper time in an expanding
solution with γ ≥ 1. -/
theorem Solution.bound (h : Solution γ f a b) (hγ : 1 ≤ γ)
    (h₀ : t₀ ∈ Ioo a b) (he : 0 < theta (f t₀)) (ht : t ∈ Ioo a b)
    (hle : t₀ ≤ t) (hT : t ≤ T) : ‖f t‖ ≤ boundAt (f t₀) (T-t₀) := by
  have hi (s) (hs : s ∈ Icc t₀ t) : s ∈ Ioo a b :=
    ⟨h₀.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
  have ha (s) (hs : s ∈ Icc t₀ t) : theta (f s) ≤ theta (f t₀) :=
    h.antitone hγ h₀ (hi s hs) hs.1
  have hc (s) (hs : s ∈ Icc t₀ t) := control (h.positive s (hi s hs))
    ((solution_iff (hi s hs)).mp h).2.1 (h.expanding h₀ he (hi s hs))
  have hA := scale_bound (A := fun s => f s 0) (H := fun s => f s 2) hle hT he.le
    (fun s hs => (h.rates s (hi s hs)).1) (fun s hs => (hc s hs).1.trans (ha s hs))
  have hD := scale_bound (A := fun s => f s 1) (H := fun s => f s 3) hle hT he.le
    (fun s hs => (h.rates s (hi s hs)).2) (fun s hs => (hc s hs).2.1.trans (ha s hs))
  have hpos := h.positive _ h₀
  rw [Real.norm_eq_abs (f t₀ 0), abs_of_pos hpos.1] at hA
  rw [Real.norm_eq_abs (f t₀ 1), abs_of_pos hpos.2.1] at hD
  have he₁ := h.expanding h₀ he ht
  have he₂ := ha t ⟨hle, le_rfl⟩
  have he₃ := pow_le_pow_left₀ he₁.le he₂ 2
  obtain ⟨h₂, h₃, h₆, h₄, h₅⟩ := hc t ⟨hle, le_rfl⟩
  have hn := add_pos hpos.1 hpos.2.1
  have hmul := mul_pos hn (Real.exp_pos (theta (f t₀) * (T - t₀)))
  have hs := sq_nonneg (theta (f t₀))
  unfold boundAt
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖f t 0‖ ≤ _
    linarith [norm_nonneg (f t 1)]
  · change ‖f t 1‖ ≤ _
    linarith [norm_nonneg (f t 0)]
  · change ‖f t 2‖ ≤ _
    rw [Real.norm_eq_abs]
    linarith
  · change ‖f t 3‖ ≤ _
    rw [Real.norm_eq_abs]
    linarith
  · change ‖f t 4‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (h.positive _ ht).2.2.1]
    linarith
  · change ‖f t 5‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (h.positive _ ht).2.2.2]
    linarith
  · change ‖f t 6‖ ≤ _
    rw [Real.norm_eq_abs]
    linarith


end PhyslibElectromagnetism.Curved.Bianchi
