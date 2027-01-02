/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SmithWill
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular singular subtraction on the Schwarzschild source sphere

At fixed areal radius b let s = √(2−2 cos θ) be the dimensionless
chordal distance on the unit sphere. In the radial component of the
physical force, the pole is proportional to 1/s. We determine its
coefficient directly from the off-axis Maxwell solution. Removing
only that term gives the same finite part as symmetric radial splitting.
On the photon sphere the coefficient vanishes.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson
open GeneralRelativity.Metrics.Spherical Filter
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)

variable {M b q c s : ℝ}

/-- The nonvanishing factor of D on the source sphere. -/
def chordScale (M b s : ℝ) := Real.sqrt (b*(b-2*M) + M^2 * s^2/4)

/-- Smooth numerator of the singular part of the angular force. -/
def chordProfile (M b s : ℝ) := (b*(b-2*M) + M^2*s^2/2) / chordScale M b s -
  b^2*(b-2*M)*(b-M) / (2 * chordScale M b s ^ 3)

/-- Coefficient of the 1/s singularity in the measured radial force. -/
def pole (M b q : ℝ) := q^2 / b^3 * (b*(b-3*M) / (2 * Real.sqrt (b*(b-2*M))))

/-- Radial force sampled off-axis at fixed areal radius b. -/
def transverse (M b q c s : ℝ) := localForce M b q c b (Real.arccos (1-s^2/2))

/-- The angular denominator remains positive even at s = 0. -/
theorem positive_scale (hM : 0 < M) (hb : 2*M < b) (s : ℝ) : 0 < chordScale M b s := by
  have ha : 0 < b := by linarith
  have hd := sub_pos.mpr hb
  unfold chordScale
  positivity

private theorem factor (hM : 0 < M) (hb : 2*M < b) (hs : 0 < s) :
    D M b b (1-s^2/2) = s * chordScale M b s := by
  have h := positive_scale hM hb s
  rw [D, show square M b b (1-s^2/2) = (s * chordScale M b s)^2 by
    unfold square chordScale
    have ha : 0 < b := by linarith
    have hd := sub_pos.mpr hb
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring, Real.sqrt_sq (mul_pos hs h).le]

/-- Exact measured force on the punctured source sphere. -/
theorem transverse_eq (q c : ℝ) (hM : 0 < M) (hb : 2*M < b) (hs : 0 < s) (hu : s < 2) :
    transverse M b q c s = q^2/b^3 * (c + chordProfile M b s / s) := by
  let θ := Real.arccos (1-s^2/2)
  let x : SpaceTime 3 := ⟨fun i => if i = R₁ then b else if i = P₂ then θ else 0⟩
  have ht : Real.cos θ = 1-s^2/2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hz : Real.cos θ < 1 := by rw [ht]; nlinarith
  have hsq : 0 < square M b (radius x) (Real.cos (polar x)) :=
    positive hM hb hb hz.le (Or.inr hz)
  have hn : b ≠ 0 := by linarith
  have hp : 0 < (schwarzschild M).metricFn b :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < b)).mpr hb)
  have ha := (Real.sqrt_pos.mpr hp).ne'
  have hd := (positive_scale hM hb s).ne'
  change q * _ * field (potential M b q c) x R₁ T₀ * _ = _
  rw [field_eq (x := x) q c hn hsq]
  simp only [electric, ite_true, reduceCtorEq, ite_false, sub_zero]
  change q * _ * (radial M b q c b (Real.cos θ) / b^2) * _ = _
  rw [ht]
  unfold radial kernel N chordProfile
  rw [factor hM hb hs]
  field_simp
  ring

/-- The value at zero fixes the coefficient of the angular pole. -/
theorem chord_leading (q : ℝ) (hM : 0 < M) (hb : 2*M < b) :
    q^2/b^3 * chordProfile M b 0 = pole M b q := by
  have hn : b ≠ 0 := by linarith
  have hp : 0 < b * (b-2*M) := mul_pos (by linarith) (by linarith)
  have ht := (Real.sqrt_pos.mpr hp).ne'
  simp only [pole, chordProfile, chordScale, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

private theorem flat (hM : 0 < M) (hb : 2*M < b) : HasDerivAt (chordProfile M b) 0 0 := by
  have hh : 0 < b * (b-2*M) := mul_pos (by linarith) (by linarith)
  have hn := (positive_scale hM hb 0).ne'
  have hs : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
  have hd : HasDerivAt (chordScale M b) 0 0 := by
    apply ((((hs.const_mul (M^2)).div_const 4).const_add (b*(b-2*M))).sqrt
      (by simpa using hh.ne')).congr_deriv
    simp
  have he := (((hs.const_mul (M^2)).div_const 2).const_add (b*(b-2*M))).fun_div hd hn
  have hg := (hasDerivAt_const (0:ℝ) (b^2*(b-2*M)*(b-M))).fun_div
    ((hd.fun_pow 3).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn))
  apply (he.fun_sub hg).congr_deriv
  simp

/-- Only the leading angular pole must be removed. The limit of the
subtracted force is q²c/b³, also obtained by radial splitting. -/
theorem transverse_limit (q c : ℝ) (hM : 0 < M) (hb : 2*M < b) :
    Tendsto (fun s => transverse M b q c s - pole M b q / s) (𝓝[>] 0) (𝓝 (q^2*c/b^3)) := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp (flat hM hb)).2
  have ht := (he.const_add c).const_mul (q^2/b^3)
  rw [add_zero, show q^2/b^3 * c = q^2*c/b^3 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 2))] with s hs hu
  rw [transverse_eq q c hM hb hs hu, ← chord_leading q hM hb, slope_def_field]
  ring

/-- At b = 3M the radial force has a finite transverse limit without
subtraction. This statement concerns only the radial component. -/
theorem photon_limit (q c : ℝ) (hM : 0 < M) :
    Tendsto (transverse M (3*M) q c) (𝓝[>] 0) (𝓝 (q^2*c/(3*M)^3)) := by
  simpa [pole] using transverse_limit q c hM (show 2*M < 3*M by linarith)

end PhyslibElectromagnetism.Curved.Copson
