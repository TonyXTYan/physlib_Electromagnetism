/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.AngularSubtraction
public import PhyslibElectromagnetism.Curved.ChordLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A convergent angular mode sum for the static self-force

Project the measured radial force on the source sphere onto Legendre
modes, using the measure s ds in chordal distance. Each coefficient is
finite. The leading angular pole contributes the same number to every
degree. We subtract that number inside the sum and prove convergence
of ordinary, degree-ordered partial sums to the Smith–Will value for
a neutral black hole. The proof uses no summability prescription.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson
open Filter Set MeasureTheory
open scoped Topology

variable {M b q c r : ℝ}

private theorem reciprocal (hM : 0 < M) (hb : 2*M < b) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ ∀ s,
      (chordScale M b s)⁻¹ = (chordScale M b 0)⁻¹ + s^2 * G s := by
  let E := chordScale M b
  have hp (s : ℝ) : 0 < b*(b-2*M) + M^2*s^2/4 := by
    have hh : 0 < b := by linarith
    have hs := sub_pos.mpr hb
    positivity
  have he : ContDiff ℝ 2 E :=
    (contDiff_const.add ((contDiff_const.mul (contDiff_id.pow 2)).div_const 4)).sqrt
      (fun s => (hp s).ne')
  have hE (s : ℝ) : 0 < E s := positive_scale hM hb s
  refine ⟨fun s => -(M^2) / (4 * (E s + E 0) * E s * E 0), ?_, ?_⟩
  · exact contDiff_const.div
      (((contDiff_const.mul (he.add contDiff_const)).mul he).mul contDiff_const)
      (by intro s; have := hE s; have := hE 0; positivity)
  intro s
  have eq (t : ℝ) : E t ^ 2 = b*(b-2*M) + M^2*t^2/4 := Real.sq_sqrt (hp t).le
  have h₁ := hE s
  have h₂ := hE 0
  change (E s)⁻¹ = (E 0)⁻¹ + s^2 * (-(M^2) / (4 * (E s + E 0) * E s * E 0))
  field_simp
  nlinarith [eq s, eq 0]

private theorem smooth_remainder (hM : 0 < M) (hb : 2*M < b) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ ∀ s,
      chordProfile M b s = chordProfile M b 0 + s^2 * G s := by
  obtain ⟨g,hg,he⟩ := reciprocal hM hb
  let R (s : ℝ) := (chordScale M b s)⁻¹
  have hr : ContDiff ℝ 2 R := by
    rw [show R = fun s => R 0 + s^2 * g s from funext he]
    exact contDiff_const.add ((contDiff_id.pow 2).mul hg)
  let A := b*(b-2*M)
  let B := b^2*(b-2*M)*(b-M)/2
  let G (s : ℝ) := A * g s + M^2/2 * R s -
    B * g s * (R s ^ 2 + R s * R 0 + R 0 ^ 2)
  refine ⟨G, ?_, ?_⟩
  · exact ((contDiff_const.mul hg).add (contDiff_const.mul hr)).sub
      ((contDiff_const.mul hg).mul
        (((hr.pow 2).add (hr.mul contDiff_const)).add contDiff_const))
  intro s
  have hf (t : ℝ) : chordProfile M b t = (A + M^2*t^2/2) * R t - B * R t^3 := by
    unfold chordProfile A B R
    have hh := (positive_scale hM hb t).ne'
    field_simp
  have h₁ : R s - R 0 = s^2 * g s := by exact sub_eq_iff_eq_add'.mpr (he s)
  rw [hf s,hf 0]
  unfold G
  linear_combination (A - B * (R s ^ 2 + R s * R 0 + R 0 ^ 2)) * h₁

/-- The actual Legendre coefficient at the pole, before subtraction.
The integration variable is angular chordal distance. -/
def forceMode (M b q c : ℝ) (l : ℕ) :=
  Chord.mode (fun s => s * transverse M b q c s) l

private theorem split_mode (l : ℕ) {ρ F : ℝ → ℝ} {k : ℝ}
    (hc : Continuous F) (he : ∀ s ∈ Ioo (0:ℝ) 2, ρ s = k + s * F s) :
    Chord.mode ρ l - k = Chord.mode (fun s => s * F s) l := by
  have hi : IntervalIntegrable (fun s => k * (Chord.P l s * 1)) volume 0 2 :=
    (continuous_const.mul ((Chord.continuous_P l).mul continuous_const)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s => Chord.P l s * (s * F s)) volume 0 2 :=
    ((Chord.continuous_P l).mul (continuous_id.mul hc)).intervalIntegrable _ _
  have h : (∫ s in (0:ℝ)..2, Chord.P l s * ρ s) =
      ∫ s in (0:ℝ)..2, k * (Chord.P l s * 1) + Chord.P l s * (s * F s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    dsimp only
    rw [he s hs]
    ring
  have h₁ := Chord.singular l
  unfold Chord.mode at *
  rw [h, intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul]
  linear_combination k * h₁

/-- The observed force times the angular Jacobian has a continuous
extension. After the pole is removed the force itself extends as a
C² function of chordal distance. -/
theorem regular_chord (q c : ℝ) (hM : 0 < M) (hb : 2*M < b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ F 0 = q^2*c/b^3 ∧
      ∀ s ∈ Ioo (0:ℝ) 2, s * transverse M b q c s = pole M b q + s * F s := by
  obtain ⟨G,hg,he⟩ := smooth_remainder hM hb
  let F (s : ℝ) := q^2/b^3 * (c + s * G s)
  have hf : ContDiff ℝ 2 F :=
    contDiff_const.mul (contDiff_const.add (contDiff_id.mul hg))
  refine ⟨F,hf,by unfold F; ring,?_⟩
  intro s hs
  rw [transverse_eq q c hM hb hs.1 hs.2, he s, ← chord_leading q hM hb]
  unfold F
  have hn := hs.1.ne'
  field_simp
  ring

/-- Absolute integrability of every force mode before subtraction. -/
theorem mode_integrable (q c : ℝ) (hM : 0 < M) (hb : 2*M < b) (l : ℕ) :
    IntervalIntegrable (fun s => Chord.P l s * (s * transverse M b q c s)) volume 0 2 := by
  obtain ⟨F,hf,_,he⟩ := regular_chord q c hM hb
  have hc : Continuous (fun s => Chord.P l s * (pole M b q + s * F s)) :=
    (Chord.continuous_P l).mul (continuous_const.add (continuous_id.mul hf.continuous))
  have hi := hc.intervalIntegrable (μ := volume) 0 2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 2)] at hi ⊢
  exact hi.congr_fun (fun s hs => congrArg (Chord.P l s * ·) (he s hs).symm) measurableSet_Ioo

/-- Subtraction of the local pole from each mode gives the static
finite part. The sum starts with ℓ = 0 and includes every degree. -/
theorem mode_limit (q c : ℝ) (hM : 0 < M) (hb : 2*M < b) :
    Tendsto (fun l => ∑ n ∈ Finset.range (l+1), (forceMode M b q c n - pole M b q))
      atTop (𝓝 (q^2*c / b^3)) := by
  obtain ⟨F,hf,h₀,he⟩ := regular_chord q c hM hb
  rw [← h₀]
  apply (Chord.reconstruct hf).congr
  intro l
  apply Finset.sum_congr rfl
  intro n _
  symm
  exact split_mode n hf.continuous he

/-- On a neutral hole the degree-ordered sum and the symmetric radial
point-splitting prescription yield the same outward force. -/
theorem smith_will_modes (hM : 0 < M) (hb : 2*M < b) (hq : q ≠ 0)
    (hr : 2*M < r) (hs : r < b) (hc : enclosed M b q c r = 0) :
    Tendsto (fun l => ∑ n ∈ Finset.range (l+1), (forceMode M b q c n - pole M b q))
      atTop (𝓝 (q^2*M / b^3)) ∧
    Tendsto (average M b q c) (𝓝[>] 0) (𝓝 (q^2*M / b^3)) := by
  have he := (neutral_iff hM hb hq hr hs (show b < b+1 by linarith)).1.mp hc
  rw [he]
  exact ⟨mode_limit q M hM hb, finite_part q M hM hb⟩

end PhyslibElectromagnetism.Curved.Copson
