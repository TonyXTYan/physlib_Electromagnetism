/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.FinitePart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rectilinear motion under the finite retarded recoil

Use Gaussian charge units, c = 1 and signature (−,+,+,+). A signed
rapidity ρ along the x axis determines the unit four-velocity, with
signed proper acceleration α = dρ/dτ. The longitudinal electric field
Fₓ₀ = E along the particle is prescribed as a function of proper time.
The external sources producing E are outside the model. As in
`FinitePart`, both cuts of the retarded tube precede the evaluation
event. The equation for the finite recoil reduces exactly to a scalar
equation for α. We study its free and terminal-value solutions.

The time direction of a boundary condition matters. A finite recoil
computed entirely from the past can still admit exponential growth.
Selecting a solution by future quiescence can give acceleration before
an applied pulse.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadiationReaction.Line

open Slice Fluid Set Filter MeasureTheory
open scoped Topology

local notation "X" => (space 0)

/-- Future unit four-velocity of rectilinear motion at rapidity r. -/
def velocity (r : ℝ) (i : Idx) : ℝ :=
  if i = time then Real.cosh r else if i = X then Real.sinh r else 0

/-- The positive unit spatial axis of the instantaneous rest frame. -/
def direction (r : ℝ) (i : Idx) : ℝ :=
  if i = time then Real.sinh r else if i = X then Real.cosh r else 0

/-- Four-acceleration along the moving spatial axis. -/
def acceleration (ρ α : ℝ → ℝ) (t : ℝ) (i : Idx) :=
  α t * direction (ρ t) i

/-- The external field has only a longitudinal electric component. -/
def electric (E : ℝ) (i k : Idx) : ℝ :=
  if i = X ∧ k = time then E else if i = time ∧ k = X then -E else 0

/-- The equation of motion for differentiable signed acceleration and
dρ/dτ = α. The recoil is the limit of the retarded stress flux between
emission times τ−2R and τ−2R/3 after the Coulomb mass subtraction. -/
def Motion (m q : ℝ) (E ρ α : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt ρ (α t) t) ∧ Differentiable ℝ α ∧
    ∀ t, Tendsto (fun R i => external q (electric (E t)) (velocity (ρ t)) i +
      subtracted q (-2) (-(2/3)) (velocity ∘ ρ) (acceleration ρ α) t R i)
        (𝓝[>] 0) (𝓝 (fun i => m * acceleration ρ α t i))

variable {m q t b : ℝ} {E ρ α : ℝ → ℝ}

private theorem split (v w : Form) :
    mink v w = -(v time * w time) + ∑ i, v (space i) * w (space i) := by
  simp only [mink, Charged.pair, eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fintype.sum_sum_type, time, space]

/-- The rapidity parametrisation realises the proper-time hypothesis. -/
theorem proper (hρ : ∀ s, HasDerivAt ρ (α s) s) (t : ℝ) :
    ProperAt (velocity ∘ ρ) (acceleration ρ α) t := by
  apply Eventually.of_forall
  intro s
  refine ⟨by simpa [velocity] using Real.cosh_pos (ρ s), ?_, ?_⟩
  · simp [split, velocity, time, space]
    linear_combination -(Real.cosh_sq_sub_sinh_sq (ρ s))
  · intro i
    by_cases ht : i = time
    · simpa [acceleration, direction, velocity, ht, mul_comm] using (hρ s).cosh
    by_cases hx : i = X
    · simpa [acceleration, direction, velocity, hx, time, space, mul_comm] using (hρ s).sinh
    simpa [acceleration, direction, velocity, ht, hx] using hasDerivAt_const s (0 : ℝ)

/-- The invariant acceleration is the square of the signed scalar α. -/
theorem norm (ρ α : ℝ → ℝ) (t : ℝ) :
    mink (acceleration ρ α t) (acceleration ρ α t) = α t ^ 2 := by
  simp [split, acceleration, direction, time, space]
  linear_combination (α t)^2 * Real.cosh_sq_sub_sinh_sq (ρ t)

private theorem jerk (hρ : HasDerivAt ρ (α t) t) (hα : HasDerivAt α b t) (i : Idx) :
    HasDerivAt (fun s => acceleration ρ α s i)
      (b * direction (ρ t) i + α t ^ 2 * velocity (ρ t) i) t := by
  have hd : HasDerivAt (fun s => direction (ρ s) i) (velocity (ρ t) i * α t) t := by
    by_cases ht : i = time
    · simpa [direction, velocity, ht] using hρ.sinh
    by_cases hx : i = X
    · simpa [direction, velocity, hx, time, space] using hρ.cosh
    simpa [direction, velocity, ht, hx] using hasDerivAt_const t (0 : ℝ)
  apply (hα.mul hd).congr_deriv
  ring

private theorem force (q E r : ℝ) (i : Idx) :
    external q (electric E) (velocity r) i = q * E * direction r i := by
  by_cases ht : i = time
  · simp [external, Plasma.force, electric, velocity, direction, ht, time, space, mul_assoc]
  by_cases hx : i = X
  · simp [external, Plasma.force, electric, velocity, direction, hx, time, space, mul_assoc]
  simp [external, Plasma.force, electric, direction, ht, hx]

private theorem coefficient_pos (hq : q ≠ 0) : 0 < coefficient q := by
  unfold coefficient
  positivity

private theorem limit (q : ℝ) (E : ℝ → ℝ) (hρ : ∀ t, HasDerivAt ρ (α t) t)
    (hd : Differentiable ℝ α) (t : ℝ) :
    Tendsto (fun R i => external q (electric (E t)) (velocity (ρ t)) i +
      subtracted q (-2) (-(2/3)) (velocity ∘ ρ) (acceleration ρ α) t R i) (𝓝[>] 0)
      (𝓝 (fun i => (q * E t + coefficient q * deriv α t) * direction (ρ t) i)) := by
  have hj := jerk (hρ t) (hd t).hasDerivAt
  have hc : ∀ᶠ s in 𝓝 t, ∀ i, ContinuousAt (fun l => acceleration ρ α l i) s :=
    Eventually.of_forall fun s i => (jerk (hρ s) (hd s).hasDerivAt i).continuousAt
  have hh := past_cuts q (proper hρ t) hc hj
  apply tendsto_pi_nhds.mpr
  intro i
  have he := (tendsto_pi_nhds.mp hh i).const_add
    (external q (electric (E t)) (velocity (ρ t)) i)
  rw [force, reaction, norm] at he
  simp only [Function.comp_apply, add_sub_cancel_right] at he
  simp only [force, add_mul, mul_assoc (coefficient q)]
  exact he

/-- Exact scalar equation for rectilinear motion with nonzero charge.
The independent variable is proper time. No bound on speed or acceleration
beyond the rapidity parametrisation is required. -/
theorem motion_iff (hq : q ≠ 0) :
    Motion m q E ρ α ↔ (∀ t, HasDerivAt ρ (α t) t) ∧
      ∀ t, HasDerivAt α ((m * α t - q * E t) / coefficient q) t := by
  constructor
  · rintro ⟨hρ, hd, h⟩
    refine ⟨hρ, fun t => (hd t).hasDerivAt.congr_deriv ?_⟩
    have he := congrFun (tendsto_nhds_unique (h t) (limit q E hρ hd t)) X
    simp only [acceleration, ← mul_assoc] at he
    have hX : direction (ρ t) X ≠ 0 := by
      simpa [direction, space, time] using (Real.cosh_pos (ρ t)).ne'
    have ha := mul_right_cancel₀ hX he
    rw [eq_div_iff (coefficient_pos hq).ne']
    linear_combination -ha
  · rintro ⟨hρ, h⟩
    have hd : Differentiable ℝ α := fun t => (h t).differentiableAt
    refine ⟨hρ, hd, fun t => ?_⟩
    have he := limit q E hρ hd t
    rw [(h t).deriv, mul_div_cancel₀ _ (coefficient_pos hq).ne',
      add_sub_cancel] at he
    simpa only [acceleration, mul_assoc] using he

/-- Rapidity obtained by accumulating signed proper acceleration, with
initial rapidity zero. -/
def rapidity (α : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, α s

private theorem realise (hq : q ≠ 0)
    (hα : ∀ t, HasDerivAt α ((m * α t - q * E t) / coefficient q) t) :
    Motion m q E (rapidity α) α := by
  have hc : Continuous α := continuous_iff_continuousAt.mpr fun t => (hα t).continuousAt
  exact (motion_iff hq).mpr ⟨fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt, hα⟩

/-- A growing proper acceleration in the absence of any applied field.
Its initial signed magnitude is one. -/
def free (m q : ℝ) (t : ℝ) := Real.exp (m / coefficient q * t)

/-- Exact relativistic runaway for positive mass and nonzero charge. The
solution exists for every finite proper time and the proper acceleration
tends to infinity. -/
theorem runaway (hm : 0 < m) (hq : q ≠ 0) :
    Motion m q (fun _ => 0) (rapidity (free m q)) (free m q) ∧
      free m q 0 = 1 ∧ Tendsto (free m q) atTop atTop := by
  refine ⟨realise hq (fun t => ?_), by simp [free], ?_⟩
  · apply ((hasDerivAt_id' t).const_mul (m / coefficient q)).exp.congr_deriv
    unfold free
    ring
  · exact Real.tendsto_exp_atTop.comp (tendsto_const_nhds.pos_mul_atTop
      (div_pos hm (coefficient_pos hq)) tendsto_id)

/-- Integrating-factor weight applied to the electric driving term. -/
def weighted (m q : ℝ) (E : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(m / coefficient q * t)) * (q * E t / coefficient q)

/-- The final-value solution with zero acceleration at T. -/
def terminal (m q : ℝ) (E : ℝ → ℝ) (T t : ℝ) :=
  Real.exp (m / coefficient q * t) * ∫ s in t..T, weighted m q E s

private theorem continuous_weighted (m q : ℝ) (hE : Continuous E) :
    Continuous (weighted m q E) := by
  unfold weighted
  fun_prop

/-- For any continuous prescribed electric field, imposing zero
acceleration at T yields a solution of the full four-component recoil
equation at every proper time. -/
theorem terminal_motion (m T : ℝ) (hq : q ≠ 0) (hE : Continuous E) :
    Motion m q E (rapidity (terminal m q E T)) (terminal m q E T) := by
  apply realise hq
  intro t
  have hw := continuous_weighted m q hE
  have hi := intervalIntegral.integral_hasDerivAt_left (hw.intervalIntegrable t T)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (m / coefficient q)).exp
  apply (he.mul hi).congr_deriv
  unfold terminal
  rw [weighted, mul_neg, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]
  ring

/-- An exact transfer identity between any two events on a solution.
The external field is evaluated along the trajectory. -/
theorem transfer (hq : q ≠ 0) (hE : Continuous E)
    (h : Motion m q E ρ α) (t T : ℝ) :
    Real.exp (-(m / coefficient q * t)) * α t =
      Real.exp (-(m / coefficient q * T)) * α T + ∫ s in t..T, weighted m q E s := by
  have ha := ((motion_iff hq).mp h).2
  let P := fun s => Real.exp (-(m / coefficient q * s)) * α s
  have hd (s : ℝ) : HasDerivAt P (-weighted m q E s) s := by
    apply ((((hasDerivAt_id' s).const_mul (m / coefficient q)).neg.exp).mul
      (ha s)).congr_deriv
    unfold weighted
    simp only [Pi.neg_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_weighted m q hE).neg.intervalIntegrable t T)
  rw [intervalIntegral.integral_neg] at hi
  dsimp only [P] at hi
  linear_combination hi

/-- Uniqueness of signed acceleration given a terminal condition. -/
theorem terminal_unique {T : ℝ} (hq : q ≠ 0) (hE : Continuous E)
    (h : Motion m q E ρ α) (hT : α T = 0) :
    α = terminal m q E T := by
  funext t
  have he := transfer hq hE h t T
  rw [hT, mul_zero, zero_add] at he
  rw [terminal, ← he, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem no_drive {T : ℝ} (m q : ℝ) (h0 : ∀ s ≥ T, E s = 0) (ht : T ≤ t) :
    (∫ s in T..t, weighted m q E s) = 0 := by
  rw [← intervalIntegral.integral_zero (a := T) (b := t) (μ := volume) (E := ℝ)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp [weighted, h0 s hs.1]

/-- A field switched off after T gives identically zero acceleration
there for the final-value solution. -/
theorem terminal_after {T : ℝ} (m q : ℝ) (h0 : ∀ s ≥ T, E s = 0) (ht : T ≤ t) :
    terminal m q E T t = 0 := by
  rw [terminal, intervalIntegral.integral_symm, no_drive m q h0 ht, neg_zero, mul_zero]

/-- For positive mass, future boundedness alone forces the final-value
solution if the applied field is eventually zero. -/
theorem bounded_unique {T : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hE : Continuous E)
    (h0 : ∀ s ≥ T, E s = 0) (h : Motion m q E ρ α)
    (hb : ∃ K, ∀ᶠ s in atTop, |α s| ≤ K) :
    α = terminal m q E T := by
  apply terminal_unique hq hE h
  obtain ⟨K, hk⟩ := hb
  have hz : Tendsto (fun s => Real.exp (-(m / coefficient q * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_const_nhds.pos_mul_atTop (div_pos hm (coefficient_pos hq)) tendsto_id)
  have hkz := hz.mul_const K
  rw [zero_mul] at hkz
  have hle : |Real.exp (-(m / coefficient q * T)) * α T| ≤ 0 := by
    apply ge_of_tendsto hkz
    filter_upwards [hk, eventually_ge_atTop T] with s hs ht
    rw [transfer hq hE h T s, no_drive m q h0 ht, add_zero, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hle)).resolve_left (Real.exp_pos _).ne'

/-- A continuous, nonnegative, compactly supported electric pulse of
duration T > 0, in proper time. -/
def pulse (T s : ℝ) := max 0 (s * (T-s))

private theorem pulse_continuous (T : ℝ) : Continuous (pulse T) := by
  unfold pulse
  fun_prop

private theorem pulse_after {T : ℝ} (hT : 0 < T) (s : ℝ) (hs : T ≤ s) :
    pulse T s = 0 := by
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hT.le.trans hs) (sub_nonpos.mpr hs))

private theorem pulse_before {T : ℝ} (m : ℝ) (hT : 0 < T) (hq : 0 < q) (ht : t ≤ 0) :
    pulse T t = 0 ∧ 0 < terminal m q (pulse T) T t := by
  have htt := lt_of_le_of_lt ht hT
  refine ⟨max_eq_left (mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr htt.le)),
    mul_pos (Real.exp_pos _) ?_⟩
  apply intervalIntegral.integral_pos htt (continuous_weighted m q (pulse_continuous T)).continuousOn
  · intro s _
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (mul_nonneg hq.le (le_max_left _ _)) (coefficient_pos hq.ne').le)
  · refine ⟨T/2, ⟨by linarith, by linarith⟩, ?_⟩
    have hp : 0 < pulse T (T/2) :=
      lt_of_lt_of_le (mul_pos (by linarith : 0 < T/2) (by linarith : 0 < T-T/2))
        (le_max_right _ _)
    exact mul_pos (Real.exp_pos _) (div_pos (mul_pos hq hp) (coefficient_pos hq.ne'))

/-- A concrete solution for positive charge and a compact electric pulse
of positive duration T. The acceleration vanishes after the pulse and is
already positive at every event preceding the pulse. -/
theorem pulse_solution {T : ℝ} (m : ℝ) (hT : 0 < T) (hq : 0 < q) :
    let a := terminal m q (pulse T) T
    Motion m q (pulse T) (rapidity a) a ∧
      (∀ s ≤ 0, pulse T s = 0 ∧ 0 < a s) ∧
      ∀ s ≥ T, pulse T s = 0 ∧ a s = 0 :=
  ⟨terminal_motion m T hq.ne' (pulse_continuous T), fun _ hs => pulse_before m hT hq hs,
    fun s hs => ⟨pulse_after hT s hs, terminal_after m q (pulse_after hT) hs⟩⟩

/-- Preacceleration is unavoidable for this pulse if the charge and
mass are positive and the proper acceleration remains bounded into the
future. No final value is prescribed. -/
theorem preacceleration {T : ℝ} (hm : 0 < m) (hq : 0 < q) (hT : 0 < T)
    (h : Motion m q (pulse T) ρ α) (hb : ∃ K, ∀ᶠ s in atTop, |α s| ≤ K) (ht : t ≤ 0) :
    pulse T t = 0 ∧ 0 < α t := by
  rw [bounded_unique hm hq.ne' (pulse_continuous T) (pulse_after hT) h hb]
  exact pulse_before m hT hq ht

end PhyslibElectromagnetism.Curved.RadiationReaction.Line
