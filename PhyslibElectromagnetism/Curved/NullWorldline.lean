/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullSource
public import PhyslibElectromagnetism.Curved.NullVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A moving source in the reduced wave equation

Let A(σ) = t(σ) − x(σ) and B(σ) = t(σ) + x(σ), with x the tortoise
coordinate. Assume increasing null clocks with continuous inverses.
The construction uses only a finite source interval. A clock can be
extended outside this interval without affecting the field.

At a point displaced by r in tortoise distance on a slice of constant
time through the event τ, exactly one of the two past null cuts
limits the history. We derive this cut from the support of the Green
function, then differentiate the two one-sided representations.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Worldline
open Filter Set MeasureTheory
open scoped Topology

variable (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ) (τ : ℝ)

/-- Source tortoise distance at parameter s. -/
def position (s : ℝ) := (B s - A s)/2

/-- The source location and both null offsets from the event at s
to a simultaneous observer displaced from the particle at τ. -/
def event (z : ℝ × ℝ) : Point :=
  (position A B z.2, A τ - z.1 - A z.2, B τ + z.1 - B z.2)

/-- Earlier of the two intersections of the null lines with the source. -/
def cut (r : ℝ) := min (A.symm (A τ-r)) (B.symm (B τ+r))

/-- Unrestricted integrand on the causal side. The parameter k = 0
keeps the whole kernel, while k = 1 subtracts the direct wavefront. -/
def inside (k : ℝ) (z : ℝ × ℝ) :=
  m z.2 / 2 * (riemann V (event A B τ z) - k)

/-- Interior derivative at fixed source parameter. -/
def gradient (z : ℝ × ℝ) :=
  m z.2 / 2 * (-du V (event A B τ z) + dv V (event A B τ z))

/-- Weighted retarded history from parameter L through τ, with k
multiples of the direct part subtracted before integration. -/
def signal (k L r : ℝ) :=
  ∫ s in L..τ, if 0 ≤ A τ-r-A s ∧ 0 ≤ B τ+r-B s then inside A B m V τ k (r,s) else 0

/-- Integrated interior derivative evaluated on the source. -/
def recoil (L : ℝ) := ∫ s in L..τ, gradient A B m V τ (0,s)

/-- The unsubtracted history is the actual convolution with the
retarded radial fundamental solution. -/
theorem convolution (L r : ℝ) :
    signal A B m V τ 0 L r = ∫ s in L..τ, m s *
      green V (position A B s) (A τ-r-A s) (B τ+r-B s) := by
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [green, inside, event]
  split <;> ring

/-- There are no contributions from source events after τ, even
when the observer is spatially displaced. -/
theorem no_future (r s : ℝ) (hs : τ < s) :
    green V (position A B s) (A τ-r-A s) (B τ+r-B s) = 0 := by
  apply ite_eq_right
  rintro ⟨hu,hv⟩
  linarith [A.strictMono hs, B.strictMono hs]

/-- The null-cone support is exactly a parameter cutoff. -/
theorem past (r s : ℝ) :
    (0 ≤ A τ-r-A s ∧ 0 ≤ B τ+r-B s) ↔ s ≤ cut A B τ r := by
  simp only [cut, le_min_iff, OrderIso.le_symm_apply, sub_nonneg]

/-- The advanced-coordinate clock limits displacements towards the hole. -/
theorem cut_left {r : ℝ} (hr : r ≤ 0) : cut A B τ r = B.symm (B τ+r) := by
  apply min_eq_right
  exact le_trans (B.symm_apply_le.mpr (by linarith)) (A.le_symm_apply.mpr (by linarith))

/-- The retarded-coordinate clock limits outward displacements. -/
theorem cut_right {r : ℝ} (hr : 0 ≤ r) : cut A B τ r = A.symm (A τ-r) := by
  apply min_eq_left
  exact le_trans (A.symm_apply_le.mpr (by linarith)) (B.le_symm_apply.mpr (by linarith))

variable {A B m V τ} {L C i j : ℝ}

/-- Near the particle the active portion of the integral runs from L
to the earlier null intersection, with no indicator in the integrand. -/
theorem active (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ) (k : ℝ) (hL : L < τ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), signal A B m V τ k L r =
      ∫ s in L..cut A B τ r, inside A B m V τ k (r,s) := by
  have hc : Continuous (cut A B τ) :=
    (A.symm.continuous.comp (continuous_const.sub continuous_id)).min
      (B.symm.continuous.comp (continuous_const.add continuous_id))
  have he : L < cut A B τ 0 := by simpa [cut] using hL
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with r hr
  have hu : cut A B τ r ≤ τ := by
    rcases le_total 0 r with hs | hs
    · rw [cut_right A B τ hs]
      exact A.symm_apply_le.mpr (by linarith)
    · rw [cut_left A B τ hs]
      exact B.symm_apply_le.mpr (by linarith)
  unfold signal
  simp_rw [past]
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hr.le]
  change (∫ s in Ioc L τ, (Iic (cut A B τ r)).indicator
    (fun t => inside A B m V τ k (r,t)) s) = _
  rw [setIntegral_indicator measurableSet_Iic, show Ioc L τ ∩ Iic (cut A B τ r) =
    Ioc L (cut A B τ r) from Set.ext fun _ =>
      ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hu⟩, h.2⟩⟩]

private theorem event_cont (A B : ℝ ≃o ℝ) (τ : ℝ) : Continuous (event A B τ) := by
  have ha := A.continuous.comp (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2))
  have hb := B.continuous.comp (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2))
  exact ((hb.sub ha).div_const 2).prodMk
    (((continuous_const.sub continuous_fst).sub ha).prodMk
      ((continuous_const.add continuous_fst).sub hb))

private theorem along_observer (A B : ℝ ≃o ℝ) (hv : Continuous V) (h : Bounded V C)
    (m : ℝ → ℝ) (τ k r s : ℝ) :
    HasDerivAt (fun x => inside A B m V τ k (x,s)) (gradient A B m V τ (r,s)) r := by
  have hu := ((hasDerivAt_id' r).const_sub (A τ)).sub_const (A s)
  have hw := ((hasDerivAt_id' r).const_add (B τ)).sub_const (B s)
  apply (((along hv h (position A B s) hu hw).sub_const k).const_mul (m s/2)).congr_deriv
  unfold gradient event
  simp

private theorem branch {f : ℝ → ℝ} {d : ℝ}
    (hv : Continuous V) (h : Bounded V C) (hm : Continuous m) (A B : ℝ ≃o ℝ)
    (k L : ℝ) (hf : HasDerivAt f d 0) (he : f 0 = τ) :
    HasDerivAt (fun r => ∫ s in L..f r, inside A B m V τ k (r,s))
      (recoil A B m V τ L + d * (m τ/2 * (1-k))) 0 := by
  have hc := event_cont A B τ
  have hu := (first_continuous hv h).1.comp hc
  have hw := (first_continuous hv h).2.comp hc
  have hF : Continuous (inside A B m V τ k) :=
    ((hm.comp continuous_snd).div_const 2).mul
      (((riemann_continuous hv h).comp hc).sub continuous_const)
  have hG : Continuous (gradient A B m V τ) :=
    ((hm.comp continuous_snd).div_const 2).mul (hu.neg.add hw)
  apply (leibniz hF hG (along_observer A B hv h m τ k) L hf he).congr_deriv
  simp [recoil, inside, event, (edges hv h (position A B τ) 0).1]


private theorem inverse {A : ℝ ≃o ℝ} (hA : HasDerivAt A i τ) (hi : 0 < i) :
    HasDerivAt A.symm i⁻¹ (A τ) := by
  exact HasDerivAt.of_local_left_inverse A.symm.continuous.continuousAt
    (f := A) (by simpa using hA) hi.ne' (Eventually.of_forall A.apply_symm_apply)

/-- The one-sided derivatives of the actual retarded signal. The two
terms independent of the interior history come from the light cone.
The clock rates i = dt/dσ − dx/dσ and j = dt/dσ + dx/dσ are positive
on a future timelike worldline. -/
theorem slopes (hv : Continuous V) (h : Bounded V C) (hm : Continuous m) (hL : L < τ)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) (hi : 0 < i) (hj : 0 < j) (k : ℝ) :
    HasDerivWithinAt (signal A B m V τ k L)
      (recoil A B m V τ L + j⁻¹ * (m τ/2 * (1-k))) (Iio 0) 0 ∧
    HasDerivWithinAt (signal A B m V τ k L)
      (recoil A B m V τ L + (-i⁻¹) * (m τ/2 * (1-k))) (Ioi 0) 0 := by
  have hc := active A B m V k hL
  have h₀ := hc.self_of_nhds
  constructor
  · have he : HasDerivAt (fun r => B.symm (B τ+r)) j⁻¹ 0 := by
      have he : HasDerivAt B.symm j⁻¹ (B τ + 0) := by simpa using inverse hB hj
      simpa [Function.comp_def] using he.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (B τ))
    apply (branch hv h hm A B k L he (by simp)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with r hr heq
      rw [heq, cut_left A B τ (le_of_lt hr)]
    · rw [h₀, cut_left A B τ le_rfl]
  · have he : HasDerivAt (fun r => A.symm (A τ-r)) (-i⁻¹) 0 := by
      have he : HasDerivAt A.symm i⁻¹ (A τ - 0) := by simpa using inverse hA hi
      simpa [Function.comp_def] using he.comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (A τ))
    apply (branch hv h hm A B k L he (by simp)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with r hr heq
      rw [heq, cut_right A B τ (le_of_lt hr)]
    · rw [h₀, cut_right A B τ le_rfl]

/-- Subtracting the universal direct response makes the two derivatives
agree. The derivative at the particle is exactly the integrated
interior field, with no endpoint term. -/
theorem subtract_direct (hv : Continuous V) (h : Bounded V C) (hm : Continuous m) (hL : L < τ)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) (hi : 0 < i) (hj : 0 < j) :
    HasDerivAt (signal A B m V τ 1 L) (recoil A B m V τ L) 0 := by
  have e := slopes hv h hm hL hA hB hi hj 1
  simp only [sub_self, mul_zero, add_zero] at e
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp e.1,
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp e.2⟩

end PhyslibElectromagnetism.Curved.NullGreen.Worldline
