/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Interaction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Recovering electromagnetic modes from compact trajectories

Use geometric units G = c = 1. On r > 2M the radial oscillator is
reconstructed from a real coefficient trajectory, and the two first-order
equations imply C² regularity and the real Maxwell radial equation. No
regular extension of the oscillatory radial profile across 2M is assumed.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Angular Filter Set Topology

variable {l : ℕ} {M ω z r : ℝ} {x : ℝ × ℝ} {q : ℝ → ℝ × ℝ}

/-- Every finite exterior radius maps to the open compact interval. -/
theorem compact_mem (hr : 2*M < r) : compact M r ∈ Ioo (0:ℝ) 1 := by
  have h := Real.sqrt_pos.2 (sub_pos.2 hr)
  exact ⟨by unfold compact; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Inversion of the compact coordinate on the exterior. -/
theorem exterior_compact (hr : 2*M < r) : exterior M (compact M r) = r := by
  let y := Real.sqrt (r-2*M)
  have hy : 0 < y := Real.sqrt_pos.2 (sub_pos.2 hr)
  have e : 1-compact M r = 1/(1+y) := by
    change 1-y/(1+y) = _
    field_simp
    ring
  rw [exterior, e, compact, div_div_div_cancel_right₀ (by positivity : 1+y ≠ 0), div_one,
    Real.sq_sqrt (sub_nonneg.mpr hr.le)]
  ring

/-- The compact coordinate extends continuously to zero at the horizon. -/
theorem compact_horizon (M : ℝ) : Tendsto (compact M) (𝓝[>] (2*M)) (𝓝 0) := by
  have h : Continuous (compact M) := by
    unfold compact
    exact (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).div
      (by fun_prop) (fun _ => by positivity)
  simpa [compact] using (h.tendsto (2*M)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (2*M)))

/-- The other endpoint is spatial infinity. -/
theorem compact_infinity (M : ℝ) : Tendsto (compact M) atTop (𝓝 1) := by
  have a : Tendsto (fun r => r-2*M) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+2*M)] with r hr
    linarith
  have ht : Tendsto (fun r => 1 + Real.sqrt (r-2*M)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp a).eventually (eventually_ge_atTop b)] with r hr
    exact hr.trans (le_add_of_nonneg_left zero_le_one)
  have h := tendsto_const_nhds (x := (1:ℝ)) (f := atTop) |>.div_atTop ht
  have t := h.const_sub 1
  rw [sub_zero] at t
  apply t.congr
  intro r
  unfold compact
  field_simp
  ring

private def gradient (M r : ℝ) :=
  1 / (2*Real.sqrt (r-2*M) * (1+Real.sqrt (r-2*M))^2)

private theorem compact_deriv (hr : 2*M < r) :
    HasDerivAt (compact M) (gradient M r) r := by
  have h := Real.sqrt_pos.2 (sub_pos.2 hr)
  have d := ((hasDerivAt_id' r).sub_const (2*M)).sqrt (sub_pos.2 hr).ne'
  apply (d.div (d.const_add 1) (by positivity)).congr_deriv
  unfold gradient
  field_simp
  ring

private theorem jacobian (hM : 0 < M) (hr : 2*M < r) :
    gradient M r * coupling l M ω (compact M r) = eigen l / ω / r^2 := by
  let y := Real.sqrt (r-2*M)
  have hy : 0 < y := Real.sqrt_pos.2 (sub_pos.2 hr)
  have hy' : y^2 = r-2*M := Real.sq_sqrt (sub_nonneg.mpr hr.le)
  have rr : 0 < r := by linarith
  have a : 1-compact M r = 1/(1+y) := by
    change 1-y/(1+y) = _
    field_simp
    ring
  have b : 2*M*(1-compact M r)^2 + (compact M r)^2 = r/(1+y)^2 := by
    rw [a]
    change 2*M*(1/(1+y))^2 + (y/(1+y))^2 = _
    field_simp
    linarith
  rw [coupling, b, a]
  change 1/(2*y*(1+y)^2) * (eigen l / ω * (2*(y/(1+y))*(1/(1+y))) / (r/(1+y)^2)^2) = _
  field_simp

/-- The tortoise derivative dθ/dr = ω/f is singular only at the excluded
horizon. -/
theorem phase_deriv (hM : 0 < M) (hr : 2*M < r) :
    HasDerivAt (phase M ω) (ω / (schwarzschild M).metricFn r) r := by
  have rr : 0 < r := by linarith
  have hp := sub_pos.mpr hr
  have hf := exterior_lapse hM hr
  apply (((hasDerivAt_id' r).add
    ((((hasDerivAt_id' r).sub_const (2*M)).log hp.ne').const_mul (2*M))).const_mul ω).congr_deriv
  rw [eq_div_iff hf.ne']
  change _ * (1 - 2*M/r) = _
  field_simp
  ring

/-- The derivative in ordinary radius after the Jacobian cancels
with the compact potential. -/
theorem trajectory.derivative (h : trajectory l M ω x q) (hM : 0 < M) (hr : 2*M < r) :
    HasDerivAt (fun s => q (compact M s))
      (drift (phase M ω r) (eigen l / ω / r^2) (q (compact M r))) r := by
  have d := h.2 _ (Ioo_subset_Icc_self (compact_mem hr))
  apply (d.scomp r (compact_deriv hr)).congr_deriv
  rw [generator, exterior_compact hr, ← jacobian (l := l) (ω := ω) hM hr]
  ext <;> simp only [drift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Real radial wave reconstructed from the compact coefficients. -/
def wave (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) :=
  position (phase M ω r) (q (compact M r))

/-- Reconstructed tortoise momentum divided by frequency. -/
def velocity (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) :=
  speed (phase M ω r) (q (compact M r))

/-- The first-order radial system, including the centrifugal term.
The two potential terms in the position derivative cancel. -/
theorem trajectory.system (h : trajectory l M ω x q) (hM : 0 < M) (hr : 2*M < r) :
    HasDerivAt (wave M ω q) ((ω / (schwarzschild M).metricFn r) * velocity M ω q r) r ∧
    HasDerivAt (velocity M ω q)
      ((eigen l / ω / r^2 - ω / (schwarzschild M).metricFn r) * wave M ω q r) r := by
  let t := phase M ω r
  let k := eigen l / ω / r^2
  let u (s : ℝ) := q (compact M s)
  have d := h.derivative hM hr
  have da : HasDerivAt (fun s => (u s).1) (-Real.sin t * k * wave M ω q r) r := by
    simpa [u, t, k, wave, drift] using! d.hasFDerivAt.fst.hasDerivAt
  have db : HasDerivAt (fun s => (u s).2) (Real.cos t * k * wave M ω q r) r := by
    simpa [u, t, k, wave, drift] using! d.hasFDerivAt.snd.hasDerivAt
  have dt := phase_deriv (ω := ω) hM hr
  constructor
  · apply ((da.mul dt.cos).add (db.mul dt.sin)).congr_deriv
    unfold t velocity speed u
    ring
  · apply ((da.neg.mul dt.sin).add (db.mul dt.cos)).congr_deriv
    unfold t k u wave position
    simp only [Pi.neg_apply]
    linear_combination (eigen l / ω / r^2 * ((q (compact M r)).1 * Real.cos (phase M ω r) + (q (compact M r)).2 * Real.sin (phase M ω r))) * Real.sin_sq_add_cos_sq (phase M ω r)


/-- The first-order equations bootstrap to C² regularity at every
exterior point, without differentiating the endpoint generator. -/
theorem trajectory.smooth (h : trajectory l M ω x q) (hM : 0 < M) :
    ContDiffOn ℝ 2 (wave M ω q) (Ioi (2*M)) := by
  have nz (s : ℝ) (hs : s ∈ Ioi (2*M)) : s ≠ 0 :=
    (lt_trans (by positivity : 0 < 2*M) (mem_Ioi.mp hs)).ne'
  have nf (s : ℝ) (hs : s ∈ Ioi (2*M)) : (schwarzschild M).metricFn s ≠ 0 :=
    (exterior_lapse hM hs).ne'
  have a : ContDiffOn ℝ 1 (fun s => ω / (schwarzschild M).metricFn s) (Ioi (2*M)) :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id nz)) nf
  have b : ContDiffOn ℝ 1 (fun s => eigen l / ω / s^2) (Ioi (2*M)) :=
    contDiffOn_const.div (contDiffOn_id.pow 2) (fun s hs => pow_ne_zero 2 (nz s hs))
  have dw : DifferentiableOn ℝ (wave M ω q) (Ioi (2*M)) :=
    fun _ hs => (h.system hM hs).1.differentiableAt.differentiableWithinAt
  have dv : ContDiffOn ℝ 1 (velocity M ω q) (Ioi (2*M)) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
      ⟨fun _ hs => (h.system hM hs).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((b.sub a).continuousOn.mul dw.continuousOn).congr
      fun _ hs => (h.system hM hs).2.deriv
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    ⟨dw, by simp, (a.mul dv).congr fun _ hs => (h.system hM hs).1.deriv⟩

/-- Reconstructed radial wave with a harmonic time factor. A time phase
of −π/2 gives the sine quadrature. -/
def mode (M ω δ : ℝ) (q : ℝ → ℝ × ℝ) : Mode where
  T t := Real.cos (ω*t + δ)
  R := wave M ω q
  time := by fun_prop

/-- The reconstructed momentum equals ω times the rotated second
component. -/
theorem trajectory.momentum (h : trajectory l M ω x q) (hM : 0 < M)
    (δ : ℝ) (hr : 2*M < r) :
    (mode M ω δ q).momentum (schwarzschild M) r = ω * velocity M ω q r := by
  change (schwarzschild M).metricFn r * deriv (wave M ω q) r = _
  rw [(h.system hM hr).1.deriv, ← mul_assoc, mul_div_cancel₀ _ (exterior_lapse hM hr).ne']

/-- A genuine solution of the spin-one radial ODE for each real
coefficient pair at the horizon. -/
theorem trajectory.solves (h : trajectory l M ω x q) (hM : 0 < M) (hw : 0 < ω)
    (δ : ℝ) : solution l (mode M ω δ q) M ω := by
  intro s hs
  refine ⟨(h.smooth hM).contDiffAt (Ioi_mem_nhds hs), ?_⟩
  have he : (mode M ω δ q).momentum (schwarzschild M) =ᶠ[𝓝 s]
      fun r => ω * velocity M ω q r :=
    eventually_of_mem (Ioi_mem_nhds hs) fun _ hr => h.momentum hM δ hr
  unfold radial
  rw [he.deriv_eq, ((h.system hM hs).2.const_mul ω).deriv]
  change _ + _ * wave M ω q s = 0
  have hf := exterior_lapse hM hs
  have rr : 0 < s := by linarith
  field_simp
  ring

end PhyslibElectromagnetism.Curved.Interaction
