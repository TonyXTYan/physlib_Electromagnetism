/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Reconstruction

/-!
# Asymptotic data for every Schwarzschild electromagnetic solution

In geometric units G = c = 1 and at positive real frequency, the
normalised Wronskian is the signed area of two rotating coefficient
pairs. Two horizon-normalised solutions therefore span every solution,
including ones given only through the differential equation. This
proves existence of both asymptotic limits and uniqueness from data
at either end without assuming an asymptotic expansion.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Angular Filter Set Topology

/-- Undo the free rotation at phase θ. -/
def coefficients (θ a b : ℝ) : ℝ × ℝ :=
  (a * Real.cos θ - b * Real.sin θ, a * Real.sin θ + b * Real.cos θ)

/-- Rotating coefficients of any real mode, using its actual radial
derivative for the momentum. -/
def data (m : Mode) (M ω r : ℝ) : ℝ × ℝ :=
  coefficients (phase M ω r) (m.R r) (m.momentum (schwarzschild M) r / ω)

/-- Signed area of a pair of real coefficient vectors. -/
def area (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- Endpoint data from the limit of the demodulated radial wave and
momentum. The filter is normally the horizon or spatial infinity. -/
def traceAt (m : Mode) (M ω : ℝ) (F : Filter ℝ) (x : ℝ × ℝ) : Prop :=
  Tendsto (data m M ω) F (𝓝 x)

/-- Linear combination with scalar coordinates x in the ordered frame
(u,v). -/
def combine (u v x : ℝ × ℝ) : ℝ × ℝ :=
  (u.1*x.1 + v.1*x.2, u.2*x.1 + v.2*x.2)

variable {l : ℕ} {M ω r : ℝ} {x y : ℝ × ℝ} {q : ℝ → ℝ × ℝ} {m n : Mode}

/-- Undoing the rotation recovers both coefficients. -/
theorem recover (θ : ℝ) (x : ℝ × ℝ) :
    coefficients θ (position θ x) (speed θ x) = x := by
  ext <;> simp only [coefficients, position, speed]
  · linear_combination x.1 * Real.sin_sq_add_cos_sq θ
  · linear_combination x.2 * Real.sin_sq_add_cos_sq θ

/-- The coordinate-radius field is determined pointwise by the data. -/
theorem recover_wave (m : Mode) (M ω r : ℝ) :
    position (phase M ω r) (data m M ω r) = m.R r := by
  simp only [position, data, coefficients]
  linear_combination m.R r * Real.sin_sq_add_cos_sq (phase M ω r)

/-- On the open exterior the coefficients of the reconstructed wave
are precisely the ones evolved by the compact flow. -/
theorem trajectory.data_eq (h : trajectory l M ω x q) (hM : 0 < M) (hw : 0 < ω)
    (δ : ℝ) (hr : 2*M < r) : data (mode M ω δ q) M ω r = q (compact M r) := by
  rw [data, h.momentum hM δ hr, mul_div_cancel_left₀ _ hw.ne']
  exact recover _ _

/-- The horizon data of the reconstructed solution is the prescribed
initial value. -/
theorem trajectory.horizon (h : trajectory l M ω x q) (hM : 0 < M) (hw : 0 < ω)
    (δ : ℝ) : traceAt (mode M ω δ q) M ω (𝓝[>] (2*M)) x := by
  have e := (h.2 0 ⟨le_rfl, zero_le_one⟩).continuousAt.tendsto.comp (compact_horizon M)
  rw [h.1] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h.data_eq hM hw δ hr).symm

/-- The limiting coefficients at infinity are read off at the second
endpoint of the compact interval. -/
theorem trajectory.infinity (h : trajectory l M ω x q) (hM : 0 < M) (hw : 0 < ω)
    (δ : ℝ) : traceAt (mode M ω δ q) M ω atTop (q 1) := by
  apply ((h.2 1 ⟨zero_le_one, le_rfl⟩).continuousAt.tendsto.comp (compact_infinity M)).congr'
  filter_upwards [eventually_gt_atTop (2*M)] with r hr
  exact (h.data_eq hM hw δ hr).symm

/-- Normalised radial current in the rotating frame. -/
theorem area_eq (m n : Mode) (M ω r : ℝ) :
    area (data m M ω r) (data n M ω r) = m.current n (schwarzschild M) r / ω := by
  simp only [area, data, coefficients, Mode.current]
  linear_combination ((m.R r * n.momentum (schwarzschild M) r -
    n.R r * m.momentum (schwarzschild M) r) / ω) * Real.sin_sq_add_cos_sq (phase M ω r)

/-- The signed area is the same at any two exterior radii. -/
theorem area_const (hM : 0 < M) (hm : solution l m M ω) (hn : solution l n M ω)
    {s : ℝ} (hr : 2*M < r) (hs : 2*M < s) :
    area (data m M ω r) (data n M ω r) = area (data m M ω s) (data n M ω s) := by
  rw [area_eq, area_eq, current_const hM hm hn hr hs]

/-- The signed area of any two traces equals the signed area in the
interior, for any nontrivial filter supported on the exterior. -/
theorem area_trace (hM : 0 < M) (hm : solution l m M ω) (hn : solution l n M ω)
    {F : Filter ℝ} [F.NeBot] (he : ∀ᶠ s in F, 2*M < s)
    (hx : traceAt m M ω F x) (hy : traceAt n M ω F y) (hr : 2*M < r) :
    area (data m M ω r) (data n M ω r) = area x y := by
  unfold traceAt at hx hy
  have h := ((hx.fst_nhds.mul hy.snd_nhds).sub (hx.snd_nhds.mul hy.fst_nhds))
  refine tendsto_nhds_unique (tendsto_const_nhds (f := F) (x := area (data m M ω r) (data n M ω r))) ?_
  apply h.congr'
  filter_upwards [he] with s hs
  exact area_const hM hm hn hs hr


/-- A real fundamental pair with its transfer columns. Its initial
frame is fixed at the horizon, including the choice of phase. -/
structure Frame (l : ℕ) (M ω : ℝ) where
  /-- The mode with cosine data at the horizon. -/
  left : Mode
  /-- The mode with sine data at the horizon. -/
  right : Mode
  /-- First transfer column, read at infinity. -/
  u : ℝ × ℝ
  /-- Second transfer column, read at infinity. -/
  v : ℝ × ℝ
  /-- Radial equation for the first solution. -/
  first : solution l left M ω
  /-- Radial equation for the second solution. -/
  second : solution l right M ω
  /-- Horizon normalisation of the first solution. -/
  h₁ : traceAt left M ω (𝓝[>] (2*M)) (1,0)
  /-- Horizon normalisation of the second solution. -/
  h₂ : traceAt right M ω (𝓝[>] (2*M)) (0,1)
  /-- Asymptotic data of the first solution at infinity. -/
  i₁ : traceAt left M ω atTop u
  /-- Asymptotic data of the second solution at infinity. -/
  i₂ : traceAt right M ω atTop v

/-- Existence of a normalised fundamental pair for arbitrary multipole
degree and positive mass and frequency. -/
theorem frame_exists (l : ℕ) (hM : 0 < M) (hw : 0 < ω) : Nonempty (Frame l M ω) := by
  obtain ⟨p, hp⟩ := trajectory_exists hM l ω (1,0)
  obtain ⟨q, hq⟩ := trajectory_exists hM l ω (0,1)
  exact ⟨⟨mode M ω 0 p, mode M ω 0 q, p 1, q 1, hp.solves hM hw 0, hq.solves hM hw 0,
    hp.horizon hM hw 0, hq.horizon hM hw 0, hp.infinity hM hw 0, hq.infinity hM hw 0⟩⟩

namespace Frame
variable (P : Frame l M ω)

/-- Unit determinant at every exterior radius. -/
theorem unit (hM : 0 < M) (hr : 2*M < r) :
    area (data P.left M ω r) (data P.right M ω r) = 1 := by
  rw [area_trace (F := 𝓝[>] (2*M)) hM P.first P.second self_mem_nhdsWithin P.h₁ P.h₂ hr]
  norm_num [area]

/-- The transfer matrix has determinant one. -/
theorem determinant (hM : 0 < M) : area P.u P.v = 1 := by
  have hr : 2*M < 2*M+1 := by linarith
  rw [← area_trace hM P.first P.second (eventually_gt_atTop _) P.i₁ P.i₂ hr, P.unit hM hr]

/-- Coordinates computed from the field and momentum at a single finite
radius. No endpoint limit is used in the definition. -/
def coords (m : Mode) : ℝ × ℝ :=
  let r := 2*M+1
  (area (data m M ω r) (data P.right M ω r), area (data P.left M ω r) (data m M ω r))

/-- At every radius, the same real coordinates recover the full state
of any solution, including at a turning point. -/
theorem expansion (hM : 0 < M) (hm : solution l m M ω) (hr : 2*M < r) :
    data m M ω r = combine (data P.left M ω r) (data P.right M ω r) (P.coords m) := by
  have ht : 2*M < 2*M+1 := by linarith
  have d := P.unit hM hr
  simp only [coords, area_const hM hm P.second ht hr, area_const hM P.first hm ht hr]
  unfold area at d
  ext <;> simp only [combine, area]
  · linear_combination -(data m M ω r).1 * d
  · linear_combination -(data m M ω r).2 * d

private theorem transfer {F : Filter ℝ} (he : ∀ᶠ s in F, 2*M < s)
    (a : traceAt P.left M ω F x) (b : traceAt P.right M ω F y)
    (hM : 0 < M) (hm : solution l m M ω) :
    traceAt m M ω F (combine x y (P.coords m)) := by
  unfold traceAt at a b ⊢
  let v := P.coords m
  have h₁ := (a.fst_nhds.mul_const v.1).add (b.fst_nhds.mul_const v.2)
  have h₂ := (a.snd_nhds.mul_const v.1).add (b.snd_nhds.mul_const v.2)
  apply (h₁.prodMk_nhds h₂).congr'
  filter_upwards [he] with r hr
  exact (P.expansion hM hm hr).symm

/-- Both asymptotic limits follow just from the C² exterior equation.
The matrix with columns u,v transports the horizon coefficients to
the infinity coefficients. -/
theorem traces (hM : 0 < M) (hm : solution l m M ω) :
    traceAt m M ω (𝓝[>] (2*M)) (P.coords m) ∧
      traceAt m M ω atTop (combine P.u P.v (P.coords m)) := by
  have a := P.transfer (F := 𝓝[>] (2*M)) self_mem_nhdsWithin P.h₁ P.h₂ hM hm
  simpa [combine] using And.intro a (P.transfer (eventually_gt_atTop _) P.i₁ P.i₂ hM hm)

/-- Any prescribed horizon coefficients give the same infinity data,
independent of the choice of compact solution or time phase. -/
theorem at_infinity (hM : 0 < M) (hm : solution l m M ω)
    (a : traceAt m M ω (𝓝[>] (2*M)) x) : traceAt m M ω atTop (combine P.u P.v x) := by
  have t := P.traces hM hm
  have he := tendsto_nhds_unique a t.1
  rw [he]
  exact t.2

include P in
/-- Equal data at the horizon determine the same solution everywhere
on the exterior. Equality is asserted only for the radial profiles. -/
theorem unique (hM : 0 < M) (hm : solution l m M ω) (hn : solution l n M ω)
    (a : traceAt m M ω (𝓝[>] (2*M)) x) (b : traceAt n M ω (𝓝[>] (2*M)) x) :
    EqOn m.R n.R (Ioi (2*M)) := by
  have h₁ := tendsto_nhds_unique (P.traces hM hm).1 a
  have h₂ := tendsto_nhds_unique (P.traces hM hn).1 b
  intro r hr
  rw [← recover_wave m M ω r, ← recover_wave n M ω r, P.expansion hM hm hr,
    P.expansion hM hn hr, h₁, h₂]

end Frame

end PhyslibElectromagnetism.Curved.Interaction
