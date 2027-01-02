/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Bifurcation
public import PhyslibElectromagnetism.Curved.Charged
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Regular rotation axes of a Kerr–Newman bifurcation chart

In either hemisphere take coordinates (V,U,X,Y), with X and Y the
first two Cartesian coordinates of the unit sphere. The sign of
u = cos θ distinguishes the hemispheres. The coefficients use only
u² = 1 − X² − Y². Write β = X dY − Y dX. The angular part of the
metric is Σ dΩ² + a² (2 B − Δ − a² (1 − u²)) β² / Σ, with
dΩ² = dX² + dY² + (X dX + Y dY)²/u² and B = r² + a².
The charts include the poles of the bifurcation sphere. Use the same
gauge, signature (−,+,+,+) and units as Bifurcation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating Charged
open Ingoing (frame sum4)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "X₂" => (Sum.inr 1 : Idx)
local notation "Y₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

/-- Squared distance from the centre of the projected hemisphere. -/
def diskSq (x : SpaceTime 3) := x X₂ ^ 2 + x Y₃ ^ 2

/-- The squared vertical coordinate of the sphere on either disk. -/
def heightSq (x : SpaceTime 3) := 1 - diskSq x

/-- The value of Σ in a disk chart. -/
def axisScale (a h : ℝ) (x : SpaceTime 3) := radius h x ^ 2 + a^2 * heightSq x

/-- The open hemisphere, away from a zero of Σ. -/
def diskValid (a h : ℝ) (x : SpaceTime 3) : Prop :=
  0 < heightSq x ∧ axisScale a h x ≠ 0

/-- Components of β = X dY − Y dX. -/
def twist (X Y : ℝ) (i : Idx) : ℝ :=
  if i = X₂ then -Y else if i = Y₃ then X else 0

/-- Components of X dX + Y dY. -/
def meridian (X Y : ℝ) (i : Idx) : ℝ :=
  if i = X₂ then X else if i = Y₃ then Y else 0

/-- Assemble a metric from its two radial coefficients, the two
mixed terms with β, and the two angular coefficients. -/
def diskComponents (vv vu vb ub S C Z X Y : ℝ) (i j : Idx) :=
  frame vv vu 0 0 0 S S i j +
    (if i = V₀ then vb else if i = U₁ then ub else 0) * twist X Y j +
    (if j = V₀ then vb else if j = U₁ then ub else 0) * twist X Y i +
    S * (meridian X Y i * meridian X Y j / Z) + C * twist X Y i * twist X Y j

/-- Kerr–Newman metric on either disk. No division by X² + Y²
appears in any coefficient. -/
def diskMetric (M a h : ℝ) (x : SpaceTime 3) : Tensor :=
  let d := h-M
  let z := offset x
  let r := radius h x
  let B := r^2+a^2
  let D := z*(z+2*d)
  let L := r+h
  let S := axisScale a h x
  let n := (S-z*L)/d
  let p := a*L/d
  diskComponents
    (x U₁ ^ 2 * (2*n*L - n^2 + diskSq x * p^2)/S) n
    (x U₁ * (a*((z+2*d)*n-S) + B*p)/S) (-a*x V₀)
    S (a^2*(2*B-D-a^2*diskSq x)/S) (heightSq x) (x X₂) (x Y₃)

/-- The regular gauge potential, with its angular part proportional
to β. -/
def diskGauge (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  (if i = V₀ then Q*x U₁*(h*radius h x - a^2*heightSq x)/((h-M)*axisScale a h x)
   else 0) + Q*radius h x*a/axisScale a h x * twist (x X₂) (x Y₃) i

private theorem analyticCoord (i : Idx) (x : SpaceTime 3) :
    AnalyticAt ℝ (fun y : SpaceTime 3 => y i) x :=
  (Lorentz.Vector.coordCLM i).analyticAt x

set_option maxHeartbeats 800000 in
/-- Both the metric and the regular potential are real analytic over
each entire open hemisphere of a simple horizon chart wherever Σ ≠ 0. -/
theorem disk_analytic (H : Simple M a Q h) (hx : diskValid a h x) (i j : Idx) :
    AnalyticAt ℝ (fun y => diskMetric M a h y i j) x ∧
    AnalyticAt ℝ (fun y => diskGauge M a Q h y i) x := by
  have hu := analyticCoord U₁ x
  have hv := analyticCoord V₀ x
  have hX := analyticCoord X₂ x
  have hY := analyticCoord Y₃ x
  have ho : AnalyticAt ℝ offset x := hu.mul hv
  have hr : AnalyticAt ℝ (radius h) x := analyticAt_const.add ho
  have hy : AnalyticAt ℝ diskSq x := (hX.pow 2).add (hY.pow 2)
  have hz : AnalyticAt ℝ heightSq x := analyticAt_const.sub hy
  have hs : AnalyticAt ℝ (axisScale a h) x :=
    (hr.pow 2).add (analyticAt_const.mul hz)
  have ht (k : Idx) : AnalyticAt ℝ (fun y : SpaceTime 3 => twist (y X₂) (y Y₃) k) x := by
    unfold twist
    split_ifs <;> fun_prop
  have hm (k : Idx) : AnalyticAt ℝ (fun y : SpaceTime 3 => meridian (y X₂) (y Y₃) k) x := by
    unfold meridian
    split_ifs <;> fun_prop
  constructor
  · unfold diskMetric diskComponents
    refine (((AnalyticAt.add ?_ ?_).add ?_).add ?_).add ?_
    · unfold frame
      split_ifs <;> fun_prop (disch := first | exact hx.2 | exact H.slope)
    · apply AnalyticAt.mul _ (ht j)
      split_ifs <;> fun_prop (disch := first | exact hx.2 | exact H.slope)
    · apply AnalyticAt.mul _ (ht i)
      split_ifs <;> fun_prop (disch := first | exact hx.2 | exact H.slope)
    · exact hs.mul (((hm i).mul (hm j)).div hz hx.1.ne')
    · refine (AnalyticAt.mul ?_ (ht i)).mul (ht j)
      fun_prop (disch := exact hx.2)
  · unfold diskGauge
    refine AnalyticAt.add ?_ (AnalyticAt.mul ?_ (ht i))
    · split_ifs <;> fun_prop (disch := exact mul_ne_zero H.slope hx.2)
    · fun_prop (disch := exact hx.2)

private theorem det_centre (vv vu vb ub S C Z : ℝ) :
    (Matrix.of (diskComponents vv vu vb ub S C Z 0 0)).det = -vu^2*S^2 := by
  let e : Idx ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_reindex_self e, Matrix.det_succ_row_zero]
  have e₀ : e.symm 0 = V₀ := by decide
  have e₁ : e.symm 1 = U₁ := by decide
  have e₂ : e.symm 2 = X₂ := by decide
  have e₃ : e.symm 3 = Y₃ := by decide
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, diskComponents, frame, twist, meridian,
    e₀, e₁, e₂, e₃, Fin.succAbove]
  ring

/-- Exact determinant on either rotation axis, including the points
at which both Kruskal coordinates vanish. -/
theorem axis_determinant (M a h : ℝ) (hX : x X₂ = 0) (hY : x Y₃ = 0) :
    (Matrix.of (diskMetric M a h x)).det =
      -((h^2+a^2)/(h-M))^2 * axisScale a h x ^ 2 := by
  have e : axisScale a h x - offset x * (radius h x+h) = h^2+a^2 := by
    simp only [axisScale, radius, heightSq, diskSq, hX, hY]
    ring
  unfold diskMetric
  rw [hX, hY, det_centre, e]

/-- At either pole of a simple horizon with Σ ≠ 0 the two tensors are
analytic and the metric determinant is strictly negative. -/
theorem axis_regular (H : Simple M a Q h) (hX : x X₂ = 0) (hY : x Y₃ = 0)
    (hs : axisScale a h x ≠ 0) :
    (Matrix.of (diskMetric M a h x)).det < 0 ∧
    ∀ i j, AnalyticAt ℝ (fun y => diskMetric M a h y i j) x ∧
      AnalyticAt ℝ (fun y => diskGauge M a Q h y i) x := by
  refine ⟨?_, disk_analytic H ⟨by simp [heightSq, diskSq, hX, hY],hs⟩⟩
  rw [axis_determinant M a h hX hY]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos
    (sq_pos_of_ne_zero (div_ne_zero H.radius H.slope))) (sq_pos_of_ne_zero hs)

/-- In particular neither pole of the bifurcation sphere needs a
separate assumption on Σ. -/
theorem pole_regular (H : Simple M a Q h) :
    (Matrix.of (diskMetric M a h 0)).det < 0 ∧
    ∀ i j, AnalyticAt ℝ (fun y => diskMetric M a h y i j) 0 ∧
      AnalyticAt ℝ (fun y => diskGauge M a Q h y i) 0 := by
  apply axis_regular H rfl rfl
  simpa [axisScale, radius, offset, heightSq, diskSq] using H.radius

end PhyslibElectromagnetism.Curved.Kruskal
