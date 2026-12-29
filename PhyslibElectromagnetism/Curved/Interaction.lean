/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RadialFlow
public import PhyslibElectromagnetism.Curved.WaveLimits
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Regular Schwarzschild scattering equations on a compact interval

Use geometric units G = c = 1. For a real electromagnetic multipole
write R = a cos θ + b sin θ and f R′/ω = −a sin θ + b cos θ, with
θ = ω(r + 2M log(r−2M)). The logarithm uses fixed reference length
one. The two real coefficients evolve without a 1/f pole. The change
z = √(r−2M)/(1+√(r−2M)) also makes the remaining oscillatory field
continuous at the horizon and infinity. Values assigned to the phase
at the singular endpoints are immaterial.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Angular Filter Set Topology
open scoped NNReal

/-- Compactified exterior radius. -/
def compact (M r : ℝ) : ℝ := Real.sqrt (r-2*M) / (1+Real.sqrt (r-2*M))

/-- Exterior radius in terms of the compact parameter 0 < z < 1. -/
def exterior (M z : ℝ) : ℝ := 2*M + (z / (1-z))^2

/-- Free-wave phase in tortoise radius. -/
def phase (M ω r : ℝ) : ℝ := ω * (r + 2*M * Real.log (r-2*M))

/-- Radial position from a pair of real free-wave coefficients. -/
def position (θ : ℝ) (x : ℝ × ℝ) := x.1 * Real.cos θ + x.2 * Real.sin θ

/-- Tortoise momentum divided by frequency. -/
def speed (θ : ℝ) (x : ℝ × ℝ) := -x.1 * Real.sin θ + x.2 * Real.cos θ

/-- Coefficient of the potential in the compact equation. In the open
interval this is (ℓ(ℓ+1)/ω) r⁻² dr/dz. -/
def coupling (l : ℕ) (M ω z : ℝ) : ℝ :=
  eigen l / ω * (2*z*(1-z)) / (2*M*(1-z)^2 + z^2)^2

/-- Linear evolution of the real coefficients after the free rotation. -/
def drift (θ k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.sin θ * k * position θ x, Real.cos θ * k * position θ x)

/-- Vector field in the compact radial coordinate. -/
def generator (l : ℕ) (M ω z : ℝ) := drift (phase M ω (exterior M z)) (coupling l M ω z)

/-- A normalised solution on the closed compact interval. -/
def trajectory (l : ℕ) (M ω : ℝ) (x : ℝ × ℝ) (q : ℝ → ℝ × ℝ) : Prop :=
  q 0 = x ∧ ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt q (generator l M ω z (q z)) z

variable {l : ℕ} {M ω z r : ℝ} {x : ℝ × ℝ} {q : ℝ → ℝ × ℝ}

private theorem drift_bound (θ k : ℝ) (y : ℝ × ℝ) : ‖drift θ k y‖ ≤ |k| * (2*‖y‖) := by
  have a : |position θ y| ≤ 2*‖y‖ := by
    rw [position, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
      (le_max_left _ _)) ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans
      (le_max_right _ _))
  have b (s : ℝ) (hs : |s| ≤ 1) : |s * k * position θ y| ≤ |k| * (2*‖y‖) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hs) a (abs_nonneg _) (abs_nonneg _)
  rw [Prod.norm_def, max_le_iff]
  exact ⟨b _ (by rw [abs_neg]; exact Real.abs_sin_le_one θ), b _ (Real.abs_cos_le_one θ)⟩

private theorem drift_lipschitz {k : ℝ} {K : ℝ≥0} (θ : ℝ) (hk : 2*|k| ≤ K) :
    LipschitzWith K (drift θ k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : drift θ k x - drift θ k y = drift θ k (x-y) := by
    ext <;> simp only [drift, position, Prod.fst_sub, Prod.snd_sub] <;> ring
  rw [dist_eq_norm, dist_eq_norm, he]
  apply (drift_bound _ _ _).trans
  rw [← mul_assoc, mul_comm |k|]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

private theorem coupling_continuous (hM : 0 < M) (l : ℕ) (ω : ℝ) :
    Continuous (coupling l M ω) := by
  have hd (z : ℝ) : 0 < 2*M*(1-z)^2 + z^2 := by
    by_cases h : z = 0
    · subst z
      norm_num
      positivity
    · positivity
  unfold coupling
  exact (by fun_prop : Continuous fun z : ℝ => eigen l / ω * (2*z*(1-z))).div
    (by fun_prop) (fun z => (pow_pos (hd z) 2).ne')

/-- The oscillatory phase itself has no endpoint limits, but the linear
system extends continuously to both endpoints. -/
theorem generator_continuous (hM : 0 < M) (l : ℕ) (ω : ℝ) (x : ℝ × ℝ) :
    Continuous (fun z => generator l M ω z x) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hc := coupling_continuous hM l ω
  by_cases h : coupling l M ω z = 0
  · have hz : generator l M ω z x = 0 := by simp [generator, drift, h]
    rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => drift_bound _ _ _)
    simpa only [h, abs_zero, zero_mul] using (hc.continuousAt (x := z)).abs.tendsto.mul_const (2*‖x‖)
  · have a : z ≠ 0 := by intro he; apply h; simp [coupling, he]
    have b : 1-z ≠ 0 := by intro he; apply h; simp [coupling, he]
    have d : exterior M z - 2*M ≠ 0 := by
      rw [exterior, add_sub_cancel_left]
      exact pow_ne_zero 2 (div_ne_zero a b)
    have e : ContinuousAt (exterior M) z := by unfold exterior; fun_prop
    have p : ContinuousAt (fun y => phase M ω (exterior M y)) z := by
      unfold phase
      exact continuousAt_const.mul (e.add (continuousAt_const.mul ((e.sub_const _).log d)))
    have pc := Real.continuous_cos.continuousAt.comp' p
    have ps := Real.continuous_sin.continuousAt.comp' p
    have v : ContinuousAt (fun y => position (phase M ω (exterior M y)) x) z :=
      (continuousAt_const.mul pc).add (continuousAt_const.mul ps)
    exact (((ps.neg.mul hc.continuousAt).mul v).prodMk
      ((pc.mul hc.continuousAt).mul v))

private def clamp (s : ℝ) : ℝ := min 1 (max 0 s)

private theorem clamp_eq (hz : z ∈ Icc (0:ℝ) 1) : clamp z = z := by
  rw [clamp, max_eq_right hz.1, min_eq_right hz.2]

private theorem global_bound (hM : 0 < M) (l : ℕ) (ω : ℝ) :
    ∃ K : ℝ≥0, ∀ s, LipschitzWith K (generator l M ω (clamp s)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((coupling_continuous hM l ω).continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨⟨2*|B|, by positivity⟩, fun s => drift_lipschitz _ ?_⟩
  have hs : clamp s ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  exact mul_le_mul_of_nonneg_left ((hB _ hs).trans (le_abs_self B)) (by norm_num : (0:ℝ) ≤ 2)

/-- Every prescribed horizon coefficient pair produces a solution all
the way to infinity, for arbitrary degree and nonzero frequency. -/
theorem trajectory_exists (hM : 0 < M) (l : ℕ) (ω : ℝ) (x : ℝ × ℝ) :
    ∃ q, trajectory l M ω x q := by
  obtain ⟨K, hk⟩ := global_bound hM l ω
  obtain ⟨q, hq, d⟩ := RadialFlow.exists_curve hk
    (fun y => (generator_continuous hM l ω y).comp (show Continuous clamp by unfold clamp; fun_prop))
    (by intro s; simp [generator, drift, position]) x
  exact ⟨q, hq, fun z hz => by simpa only [clamp_eq hz] using d z hz⟩

/-- The solution in compact coordinates is unique on the closed
interval, including both asymptotic coefficient pairs. -/
theorem trajectory.unique (h : trajectory l M ω x q) (hM : 0 < M)
    {p : ℝ → ℝ × ℝ} (g : trajectory l M ω x p) : EqOn q p (Icc (0:ℝ) 1) := by
  obtain ⟨K, hk⟩ := global_bound hM l ω
  apply ODE_solution_unique hk (fun t ht => (h.2 t ht).continuousAt.continuousWithinAt) _
    (fun t ht => (g.2 t ht).continuousAt.continuousWithinAt) _ (h.1.trans g.1.symm)
  · intro t ht
    have hz := Ico_subset_Icc_self ht
    rw [clamp_eq hz]
    exact (h.2 t hz).hasDerivWithinAt
  · intro t ht
    have hz := Ico_subset_Icc_self ht
    rw [clamp_eq hz]
    exact (g.2 t hz).hasDerivWithinAt

end PhyslibElectromagnetism.Curved.Interaction
