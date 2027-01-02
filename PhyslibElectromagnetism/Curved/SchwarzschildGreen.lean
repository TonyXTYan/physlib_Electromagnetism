/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullSource
public import PhyslibElectromagnetism.Curved.Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The retarded spin-one multipole kernel on Schwarzschild

Use the tortoise phase and the Maxwell barrier already derived for
scattering. In G = c = 1 the source radius b and observation radius r
are both greater than 2M. The inverse tortoise map exists everywhere
on the real line. The barrier peak gives an explicit global majorant,
so no assumed radial propagator or unproved convergence input is needed.

This is a Green function for one reduced radiative multipole, with
source measure dt dr*. It is not a spacetime vector Green bitensor.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open GeneralRelativity.Metrics.Spherical Interaction Angular Filter Set
open scoped Topology

variable {M r b x : ℝ} {l : ℕ}

/-- Every finite tortoise coordinate lies in the exterior image. -/
theorem onto (hM : 0 < M) (x : ℝ) : ∃ r, 2*M < r ∧ phase M 1 r = x := by
  let z := min 0 ((x-2*M-1)/(2*M))
  let a := 2*M + Real.exp z
  let b := 2*M + 1 + |x|
  have h₀ : 0 < 2*M := by positivity
  have hz : Real.exp z ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
  have ha : 2*M < a := lt_add_of_pos_right _ (Real.exp_pos _)
  have hab : a ≤ b := by unfold a b; linarith [abs_nonneg x]
  have hl : phase M 1 a ≤ x := by
    have e := (le_div_iff₀ h₀).mp (show z ≤ (x-2*M-1)/(2*M) from min_le_right _ _)
    rw [phase, one_mul, show a - 2*M = Real.exp z by unfold a; ring, Real.log_exp]
    unfold a
    linarith
  have hu : x ≤ phase M 1 b := by
    have e : 0 ≤ Real.log (b-2*M) := Real.log_nonneg (by unfold b; linarith [abs_nonneg x])
    rw [phase, one_mul]
    have hxb : x ≤ b := by unfold b; linarith [le_abs_self x]
    exact hxb.trans (le_add_of_nonneg_right (mul_nonneg h₀.le e))
  have hc : ContinuousOn (phase M 1) (Icc a b) := fun _ ht =>
    (phase_deriv hM (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hc (show x ∈ Icc _ _ from ⟨hl, hu⟩)
  exact ⟨t, ha.trans_le ht.1, he⟩

/-- Exterior areal radius as a function of tortoise distance. -/
def areal (M x : ℝ) := if h : 0 < M then (onto h x).choose else x

/-- Right inverse with its physical range. -/
theorem areal_spec (hM : 0 < M) (x : ℝ) :
    2*M < areal M x ∧ phase M 1 (areal M x) = x := by
  simpa [areal, hM] using (onto hM x).choose_spec

private theorem expands (hM : 0 < M) (hr : 2*M < r) (hb : 2*M < b) :
    |r-b| ≤ |phase M 1 r - phase M 1 b| := by
  rw [phase, phase, one_mul, one_mul]
  rcases le_total b r with hs | hs
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_log (y := r-2*M) (sub_pos.mpr hb) (by linarith)) hM.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_log (y := b-2*M) (sub_pos.mpr hr) (by linarith)) hM.le]

/-- The inverse recovers each exterior point. -/
theorem areal_phase (hM : 0 < M) (hr : 2*M < r) : areal M (phase M 1 r) = r := by
  obtain ⟨ha,he⟩ := areal_spec hM (phase M 1 r)
  have h := expands hM ha hr
  rw [he, sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- The inverse map is non-expansive in the exterior. -/
theorem areal_lipschitz (hM : 0 < M) : LipschitzWith 1 (areal M) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := expands hM (areal_spec hM x).1 (areal_spec hM y).1
  rw [(areal_spec hM x).2, (areal_spec hM y).2] at h
  simpa [Real.dist_eq] using h

/-- The tortoise Jacobian is the physical lapse function f. -/
theorem areal_deriv (hM : 0 < M) (x : ℝ) :
    HasDerivAt (areal M) ((schwarzschild M).metricFn (areal M x)) x := by
  have hr := (areal_spec hM x).1
  have hf := Multipole.exterior_lapse hM hr
  simpa only [one_div, inv_inv] using HasDerivAt.of_local_left_inverse
    (areal_lipschitz hM).continuous.continuousAt (phase_deriv (ω := 1) hM hr)
    (one_div_ne_zero hf.ne') (Eventually.of_forall fun y => (areal_spec hM y).2)

/-- Spin-one Regge–Wheeler potential in tortoise coordinates. -/
def barrier (M : ℝ) (l : ℕ) (x : ℝ) :=
  eigen l * (schwarzschild M).metricFn (areal M x) / areal M x ^ 2

/-- The barrier is continuous over the full tortoise line. -/
theorem barrier_continuous (hM : 0 < M) (l : ℕ) : Continuous (barrier M l) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hr : areal M y ≠ 0 := by linarith [(areal_spec hM y).1]
  have hc := (areal_deriv hM y).continuousAt
  exact (continuousAt_const.mul
    ((schwarzschild_differentiableAt M hr).continuousAt.comp hc)).div
    (hc.pow 2) (pow_ne_zero 2 hr)

/-- The peak at r = 3M bounds the coefficient in the null equation. -/
theorem barrier_bound (hM : 0 < M) (hl : 0 < l) :
    Bounded (barrier M l) (eigen l / (108*M^2)) := by
  refine ⟨by unfold eigen; positivity, fun x => ?_⟩
  obtain ⟨hp,hb,_⟩ := Multipole.peak l hl hM (areal_spec hM x).1
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < barrier M l x from hp)]
  apply hb.trans
  exact le_of_eq (by field_simp; ring)

/-- Radial response to a unit impulse in t and tortoise distance.
The first radius is the source and the second the observation point. -/
def response (M : ℝ) (l : ℕ) (b r t : ℝ) :=
  green (barrier M l) (phase M 1 b)
    (t - (phase M 1 r - phase M 1 b)) (t + (phase M 1 r - phase M 1 b))

/-- No field arrives before the radial light travel time. -/
theorem before_light (M : ℝ) (l : ℕ) (b r t : ℝ)
    (ht : t < |phase M 1 r - phase M 1 b|) : response M l b r t = 0 :=
  causal _ _ _ _ ht

/-- The weak radial equation for every positive electromagnetic
multipole on the Schwarzschild exterior. -/
theorem impulse (hM : 0 < M) (hl : 0 < l) (_hb : 2*M < b)
    {L N U W : ℝ} (hL : L < 0) (hN : N < 0) (hU : 0 < U) (hW : 0 < W)
    {φ φu φuv : ℝ × ℝ → ℝ} (ht : Test U W φ φu φuv) :
    (∫ u in L..U, ∫ v in N..W, response M l b
      (areal M (phase M 1 b + (v-u)/2)) ((u+v)/2) *
      (4 * φuv (u,v) + barrier M l (phase M 1 b + (v-u)/2) * φ (u,v)) / 2) = φ (0,0) := by
  have he (u v : ℝ) : response M l b (areal M (phase M 1 b + (v-u)/2)) ((u+v)/2) =
      green (barrier M l) (phase M 1 b) u v := by
    rw [response, (areal_spec hM _).2]
    congr 1 <;> ring
  simp_rw [he]
  exact weak (barrier_continuous hM l) (barrier_bound hM hl)
    (phase M 1 b) hL hN hU hW ht

end PhyslibElectromagnetism.Curved.NullGreen
