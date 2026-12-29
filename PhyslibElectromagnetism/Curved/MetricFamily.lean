/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.EinsteinHilbert
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Varying the Levi-Civita connection along a metric family

For a metric path C(s) the connection is no longer independent. Work
with the actual Christoffel symbols of each metric. Joint C² regularity
of these functions in (s,x) suffices to commute parameter and chart
derivatives. This supplies the Ricci derivative required by the
Einstein–Hilbert variation, including the boundary term.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity

open GeneralRelativity
open scoped SpaceTime Topology

local notation "ProductChart" => (ℝ × SpaceTime 3)

private def direction (f : ProductChart → ℝ) (v : ProductChart) (p : ProductChart) :=
  fderiv ℝ f p v

variable {f : ProductChart → ℝ} {x : SpaceTime 3} {s : ℝ}

private theorem parameter (h : DifferentiableAt ℝ f (s,x)) :
    HasDerivAt (fun t => f (t,x)) (direction f (1,0) (s,x)) s :=
  h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

private theorem partial_eq (h : DifferentiableAt ℝ f (s,x)) (k : Idx) :
    ∂_ k (fun y => f (s,y)) x = direction f (0, Lorentz.Vector.basis k) (s,x) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  change (fderiv ℝ (f ∘ Prod.mk s) x) (Lorentz.Vector.basis k) = _
  rw [(h.hasFDerivAt.comp x hi).fderiv]
  rfl

private theorem direction_diff {p : ProductChart} (h : ContDiffAt ℝ 2 f p) (v : ProductChart) :
    DifferentiableAt ℝ (direction f v) p :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

private theorem exchange {p : ProductChart} (h : ContDiffAt ℝ 2 f p) (u v : ProductChart) :
    direction (direction f u) v p = direction (direction f v) u p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold direction
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ p)).fderiv,
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ p)).fderiv]
  simpa only [ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add] using
    (h.isSymmSndFDerivAt (by norm_num)).eq v u

private theorem mixed (h : ContDiffAt ℝ 2 f (0,x)) (k : Idx) :
    HasDerivAt (fun t => ∂_ k (fun y => f (t,y)) x)
      (∂_ k (fun y => direction f (1,0) (0,y)) x) 0 := by
  rw [partial_eq (direction_diff h (1,0)) k, exchange h]
  apply (parameter (direction_diff h (0,Lorentz.Vector.basis k))).congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ => (t,x)) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually (h.eventually (by simp))] with t ht
  exact partial_eq (ht.differentiableAt (by norm_num)) k

/-- The induced change of the connection, computed from the actual
Levi-Civita connection along the family. -/
def induced (C : ℝ → CoordinateMetric 3) : Connection := fun x k i j =>
  fderiv ℝ (fun p : ℝ × SpaceTime 3 => (C p.1).christoffel p.2 k i j) (0,x) (1,0)

variable {C : ℝ → CoordinateMetric 3}

/-- Local regularity of the Christoffel symbols as functions of the
parameter and the chart point together. -/
def SmoothConnection (C : ℝ → CoordinateMetric 3) (x : SpaceTime 3) : Prop :=
  ∀ k i j, ContDiffAt ℝ 2 (fun p : ℝ × SpaceTime 3 => (C p.1).christoffel p.2 k i j) (0,x)

/-- Jointly C³ metric components and a jointly C² inverse suffice.
The connection need not be given separately. -/
theorem smoothConnection_of_metric
    (hg : ∀ i j, ContDiffAt ℝ 3
      (fun p : ProductChart => (C p.1).gComp p.2 i j) (0,x))
    (hi : ∀ i j, ContDiffAt ℝ 2
      (fun p : ProductChart => (C p.1).ginvComp p.2 i j) (0,x)) :
    SmoothConnection C x := by
  have d (i j k : Idx) : ContDiffAt ℝ 2
      (fun p : ProductChart => ∂_ k (fun y => (C p.1).gComp y i j) p.2) (0,x) := by
    have hh := ((hg i j).fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), Lorentz.Vector.basis k)))
    apply hh.congr_of_eventuallyEq
    filter_upwards [(hg i j).eventually (by simp)] with p hp
    exact partial_eq (hp.differentiableAt (by norm_num)) k
  intro k i j
  unfold CoordinateMetric.christoffel
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    (hi k l).mul (((d j l i).add (d i l j)).sub (d i j l)))

/-- Joint C² regularity gives differentiability of the induced connection change in the chart. -/
theorem SmoothConnection.differentiable (h : SmoothConnection C x) (k i j : Idx) :
    DifferentiableAt ℝ (fun y => induced C y k i j) x :=
  (direction_diff (h k i j) (1,0)).comp x ((differentiableAt_const (0:ℝ)).prodMk
    differentiableAt_id)

/-- Derivative of Physlib's metric Ricci tensor along an actual family
of metrics. No independent connection perturbation is supplied. -/
theorem SmoothConnection.ricci_deriv (h : SmoothConnection C x) (i j : Idx) :
    HasDerivAt (fun t => (C t).ricciComp x i j)
      (deltaRicci (C 0).christoffel (induced C) x i j) 0 :=
  ricci_derivative (Γ := fun t => (C t).christoffel) (L := induced C)
    (fun k a b => parameter ((h k a b).differentiableAt (by norm_num)))
    (fun l k a b => mixed (h k a b) l) i j


/-- The Einstein–Hilbert density differentiated along the metric path C.
The second term contains all derivatives of the induced connection. -/
theorem metric_variation (h : Regular (C 0) x) (hc : SmoothConnection C x)
    (Λ : ℝ) {D : Tensor} (hd : HasDerivAt (fun t => (C t).ginvComp x) D 0) :
    HasDerivAt (fun t => einsteinHilbert Λ ((C t).ginvComp x) ((C t).ricciComp x))
      (weight (C 0) x * pair D (geometry (C 0) Λ x) + surface (C 0) (induced C) x) 0 :=
  density_variation h Λ rfl hd rfl hc.ricci_deriv hc.differentiable

end PhyslibElectromagnetism.Curved.Gravity
