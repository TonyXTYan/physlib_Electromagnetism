/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.BianchiFuture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Focusing and dilution

Integrate the Raychaudhuri inequality on the expanding branch. This
gives a finite bound on past duration in the chart and decay of the
expansion at late times. In particular, conserved baryon number implies
unbounded comoving volume in the global future flow.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ a b t t₀ : ℝ} {f : ℝ → State} {x : State}

/-- The focusing quantity 3/θ − t is nondecreasing when γ ≥ 1. -/
theorem Solution.focusing (h : Solution γ f a b) (hγ : 1 ≤ γ)
    (h₀ : t₀ ∈ Ioo a b) (he : 0 < theta (f t₀)) :
    MonotoneOn (fun s => 3 * (theta (f s))⁻¹ - s) (Ioo a b) := by
  have hd (s) (hs : s ∈ Ioo a b) :=
    (((raychaudhuri (((solution_iff hs).mp h).2.2 s hs)
      ((solution_iff hs).mp h).2.1).fun_inv
      (h.expanding h₀ he hs).ne').const_mul 3).fun_sub (hasDerivAt_id' s)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo a b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have hp := h.positive s (interior_subset hs)
  have hE : 0 < energy (f s) := add_pos hp.2.2.1 hp.2.2.2
  have hP : 0 ≤ pressure γ (f s) := mul_nonneg (sub_nonneg.mpr hγ) hp.2.2.2.le
  have hR : 0 ≤ Real.pi * (energy (f s) + 3 * pressure γ (f s)) := by positivity
  have ht := h.expanding h₀ he (interior_subset hs)
  rw [(hd s (interior_subset hs)).deriv]
  field_simp
  unfold theta
  linarith [sq_nonneg (f s 2 - f s 3), sq_nonneg (f s 6)]

/-- The expanding homogeneous solution cannot extend arbitrarily far
into the past with positive matter and regular metric coefficients. -/
theorem Solution.past_bound (h : Solution γ f a b) (hγ : 1 ≤ γ)
    (h₀ : t₀ ∈ Ioo a b) (he : 0 < theta (f t₀)) (ht : t ∈ Ioo a b)
    (hle : t ≤ t₀) : t₀ - t < 3 * (theta (f t₀))⁻¹ := by
  have hpos := inv_pos.mpr (h.expanding h₀ he ht)
  linarith [h.focusing hγ h₀ he ht h₀ hle]

/-- The expansion decays at least as fast as the vacuum comparison
solution with the same initial expansion. -/
theorem Future.decay (F : Future γ t₀) (hγ : 1 ≤ γ)
    (hx : x ∈ expandingData) (ht : t₀ ≤ t) :
    theta (F.run x t) ≤ 3 / (t - t₀ + 3 * (theta x)⁻¹) := by
  obtain ⟨a, ha, h⟩ := F.solves x hx
  have hs := h (t+1) (by linarith)
  have hi : t₀ ∈ Ioo a (t+1) := ⟨ha, by linarith⟩
  have he : 0 < theta (F.run x t₀) := by rw [F.initial x hx]; exact hx.2.2
  have hm := hs.focusing hγ hi he hi ⟨ha.trans_le ht, by linarith⟩ ht
  dsimp only at hm
  rw [F.initial x hx] at hm
  have hp := (F.invariant hx ht).2.2
  have hq := hx.2.2
  have hD : 0 < t - t₀ + 3 * (theta x)⁻¹ :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) (by positivity)
  apply (le_div_iff₀ hD).mpr
  rw [mul_comm, ← le_div_iff₀ hp, div_eq_mul_inv]
  linarith

/-- Future expansion tends to zero. -/
theorem Future.theta_zero (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => theta (F.run x s)) atTop (𝓝 0) := by
  have hi : Tendsto (fun t => t - t₀ + 3 * (theta x)⁻¹) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro c
    filter_upwards [eventually_ge_atTop (c + t₀ - 3 * (theta x)⁻¹)] with s hs
    linarith
  exact squeeze_zero'
    ((eventually_ge_atTop t₀).mono fun _ ht => (F.invariant hx ht).2.2.le)
    ((eventually_ge_atTop t₀).mono fun _ ht => F.decay hγ hx ht) (hi.const_div_atTop 3)

/-- Baryon number and magnetic flux retain their initial values for all
future proper times. -/
theorem Future.conserved (F : Future γ t₀) (hx : x ∈ expandingData) (ht : t₀ ≤ t) :
    volume (F.run x t) * F.run x t 4 = volume x * x 4 ∧
      F.run x t 0 ^ 2 * F.run x t 6 = x 0 ^ 2 * x 6 := by
  obtain ⟨a, ha, h⟩ := F.solves x hx
  have hi : t₀ ∈ Ioo a (t+1) := ⟨ha, by linarith⟩
  have hs := conservation ((solution_iff hi).mp (h (t+1) hi.2)).2.2 hi
    (show t ∈ Ioo a (t+1) from ⟨ha.trans_le ht, by linarith⟩)
  rw [F.initial x hx] at hs
  exact hs.2

/-- Positive proper volume at every physical state. -/
theorem Physical.volume_pos (h : Physical x) : 0 < volume x :=
  mul_pos (sq_pos_of_pos h.1) h.2.1

/-- The comoving volume diverges as proper time tends to infinity. -/
theorem Future.volume_infinite (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => volume (F.run x s)) atTop atTop := by
  have hz : Tendsto (fun s => F.run x s 4) atTop (𝓝[>] 0) := by
    have hsq := (F.theta_zero hγ hx).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hsq
    have hpos : ∀ᶠ s in atTop, 0 < F.run x s 4 :=
      (eventually_ge_atTop t₀).mono fun _ hs => (F.invariant hx hs).1.2.2.1
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hpos.mono fun _ h => h.le) ?_ hsq, hpos⟩
    filter_upwards [eventually_ge_atTop t₀] with s hs
    obtain ⟨hp, hc, he⟩ := F.invariant hx hs
    exact (control hp hc he).2.2.2.1
  refine (hz.inv_tendsto_nhdsGT_zero.const_mul_atTop
    (mul_pos hx.1.volume_pos hx.1.2.2.1)).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with s hs
  rw [← (F.conserved hx hs).1]
  exact mul_inv_cancel_right₀ (F.invariant hx hs).1.2.2.1.ne' _


end PhyslibElectromagnetism.Curved.Bianchi
