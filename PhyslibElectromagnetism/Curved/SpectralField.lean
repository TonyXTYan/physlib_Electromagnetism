/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ChannelSpace
public import PhyslibElectromagnetism.Curved.WeightedSeries
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FinCases

/-!
# Reconstructing a Maxwell field from Schwarzschild scattering states

The static exterior is open, and each separated wave is C¹ there,
including the electric-parity field obtained by duality. The result
allows a countable family of incident amplitudes. The scattered field
is a classical solution wherever the series converges normally.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Scattering Set

variable {M ω : ℝ} {m n : Mode} {A B T R : ℂ} {x : SpaceTime 3}

/-- Regular part of the exterior in the spherical chart. -/
def exteriorChart (M : ℝ) : Set (SpaceTime 3) :=
  {x | 2*M < radius x ∧ 0 < Real.sin (polar x)}

/-- Both strict chart inequalities give open conditions. -/
theorem isOpen_exteriorChart (M : ℝ) : IsOpen (exteriorChart M) :=
  (isOpen_lt continuous_const (show Continuous radius from (contDiff_coord r₁ 1).continuous)).inter
    (isOpen_lt continuous_const (show Continuous (fun x => Real.sin (polar x)) from
      (contDiff_coord θ₂ 1).sin.continuous))

/-- The Schwarzschild radial and angular denominators are nonzero. -/
theorem regular_chart (hM : 0 < M) (hx : x ∈ exteriorChart M) :
    x ∈ regular (schwarzschild M) :=
  ⟨(lt_trans (by positivity : 0 < 2*M) hx.1).ne',
    (Multipole.exterior_lapse hM hx.1).ne', hx.2.ne'⟩

private theorem polarisation_smooth (hM : 0 < M) (hx : x ∈ exteriorChart M)
    (G : SpaceTime 3 → Tensor) (h : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x)
    (i j : Idx) : ContDiffAt ℝ 1 (fun y => star (schwarzschild M) G y i j) x := by
  have hr := regular_chart hM hx
  have dr : ContDiffAt ℝ 1 radius x := contDiffAt_coord r₁ 1 x
  have dp : ContDiffAt ℝ 1 polar x := contDiffAt_coord θ₂ 1 x
  have dw : ContDiffAt ℝ 1 Radial.weight x :=
    (dr.pow 2).mul (dp.sin.abs (n := 1) hr.2.2)
  have df : ContDiffAt ℝ 1 (fun y => (schwarzschild M).metricFn (radius y)) x := by
    simp only [schwarzschild_metricFn]
    exact contDiffAt_const.sub (contDiffAt_const.mul (dr.inv hr.1))
  have dg (u : Idx) :
      ContDiffAt ℝ 1 (fun y => ginvComp (schwarzschild M) y u u) x := by
    rcases u with u | u
    · simp only [ginvComp_tt]
      exact (df.inv hr.2.1).neg
    · fin_cases u
      · exact df
      · exact (dr.pow 2).inv (pow_ne_zero _ hr.1)
      · exact ((dr.pow 2).mul (dp.sin.pow 2)).inv
          (mul_ne_zero (pow_ne_zero _ hr.1) (pow_ne_zero _ hr.2.2))
  have d (a b : Idx) :
      ContDiffAt ℝ 1 (fun y => flux Radial.weight (ginvComp (schwarzschild M)) G y a b) x := by
    simp only [flux, raised]
    exact dw.mul (((dg a).mul (dg b)).mul (h a b))
  rcases i with i | i <;> rcases j with j | j <;> simp only [star, dual, complement]
  all_goals try split_ifs
  all_goals first | exact contDiffAt_const | exact d _ _ | exact (d _ _).neg

private theorem strength_smooth (l k : ℕ) (δ : ℝ) (m : Mode)
    (hr : ContDiffAt ℝ 2 m.R (radius x)) (hs : Real.sin (polar x) ≠ 0) (i j : Idx) :
    ContDiffAt ℝ 1 (fun y => field (potential l k δ m) y i j) x := by
  have d (a b : Idx) : ContDiffAt ℝ 1 (fun y => ∂_ a (fun z => potential l k δ m z b) y) x := by
    simp only [SpaceTime.deriv_eq]
    exact ((smooth l k δ m hr hs b).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  exact (d i j).sub (d j i)

/-- Each realised scattering state has continuously varying partial
derivatives, with either choice of parity. -/
theorem Channel.firstOrder (c : Channel) (hM : 0 < M)
    (h : Harmonic c.degree M c.frequency m n A B T R)
    (hx : x ∈ exteriorChart M) (i j : Idx) :
    ContDiffAt ℝ 1 (fun y => c.field M m n y i j) x := by
  have d (a b : Idx) : ContDiffAt ℝ 1 (fun y => wave c.degree c.order c.phase m n y a b) x :=
    (strength_smooth _ _ _ m (h.state.re _ hx.1).1 hx.2.ne' a b).add
      (strength_smooth _ _ _ n (h.state.im _ hx.1).1 hx.2.ne' a b)
  unfold field
  split_ifs
  · exact polarisation_smooth hM hx _ d i j
  · exact d i j

/-- Local normal convergence allows reconstruction as a vacuum field
on the entire exterior. -/
theorem LocallyNormal.reconstruct (hM : 0 < M) {F : ℕ → SpaceTime 3 → Tensor}
    (h : LocallyNormal (exteriorChart M) F)
    (hv : ∀ n, ∀ y ∈ exteriorChart M, Vacuum (schwarzschild M) (F n) y)
    (hx : x ∈ exteriorChart M) : Vacuum (schwarzschild M) (series F) x := by
  obtain ⟨s,hs,ho,hc,hu,hn⟩ := (h x hx).2
  have hr := regular_chart hM hx
  exact hn.vacuum ho hc (fun n y hy => hv n y (hu hy)) hs hr
    (schwarzschild_differentiableAt M hr.1)

/-- Simultaneous realisation with both end traces, and a single Maxwell
field whenever the unweighted sum of realised channels converges
normally. Square summability alone concerns the scattering data. -/
theorem reconstruct (c : ℕ → Channel) (hM : 0 < M) (a : PowerSpace ℕ) :
    ∃ m n : ℕ → Mode, (∀ i, Harmonic (c i).degree M (c i).frequency (m i) (n i)
      (a i 0) (a i 1) (scattering c hM a i 1) (scattering c hM a i 0)) ∧
    let F := fun i => (c i).field M (m i) (n i)
    LocallyNormal (exteriorChart M) F →
      ∀ x ∈ exteriorChart M, Vacuum (schwarzschild M) (series F) x := by
  obtain ⟨m,n,h⟩ := realise_all c hM a
  exact ⟨m,n,fun i => (h i).1,fun hn _ hx =>
    hn.reconstruct hM (fun i y hy => (h i).2 y hy.1 hy.2) hx⟩

end PhyslibElectromagnetism.Curved.SphericalWave
