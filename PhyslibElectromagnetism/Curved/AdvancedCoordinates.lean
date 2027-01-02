/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Overlap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Coordinate and gauge primitives on the overlap

Integrate the radial shifts on any interval avoiding the roots of Δ.
This constructs the change of coordinates and the gauge function whose
differentials occur in the tensor pullbacks. The advanced metric itself
requires no choice of primitives and remains defined at Δ = 0.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Ingoing
open SpaceTime GeneralRelativity Rotating
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}


variable {c : ℝ}

/-- The segment from the reference radius c to r stays in one
Boyer–Lindquist component. One may always centre the segment at r. -/
def segment (M a Q c r : ℝ) := ∀ s ∈ Set.uIcc c r, delta M a Q s ≠ 0

/-- Every overlap point has an admissible choice of integration base. -/
theorem centred (hx : Rotating.regular M a Q x) :
    segment M a Q (x R₁) (x R₁) := by
  simpa [segment] using hx.2.1

/-- A single base radius works throughout a neighbourhood of any
overlap point, so the identities below hold locally as functions. -/
theorem segment_near (hx : Rotating.regular M a Q x) :
    ∀ᶠ y in 𝓝 x, segment M a Q (x R₁) (y R₁) := by
  have hd : Continuous (delta M a Q) := by unfold delta; fun_prop
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hd.continuousAt.eventually_ne hx.2.1)
  have hr := (differentiableAt_coord R₁ x).continuousAt
  filter_upwards [hr.preimage_mem_nhds (Metric.ball_mem_nhds (x R₁) hε)] with y hy
  intro s hs
  apply he
  change y R₁ ∈ Metric.ball (x R₁) ε at hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
  rcases Set.mem_uIcc.mp hs with h | h <;> constructor <;> linarith

/-- Numerators of the two coordinate shifts. -/
def numerator (a : ℝ) (i : Idx) (r : ℝ) :=
  if i = V₀ then r^2+a^2 else if i = P₃ then a else 0

/-- An antiderivative normalised to zero at c. -/
def primitive (M a Q c : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  ∫ s in c..r, f s / delta M a Q s

private theorem derivative {r : ℝ} (h : segment M a Q c r)
    {f : ℝ → ℝ} (hf : Continuous f) :
    HasDerivAt (primitive M a Q c f) (f r / delta M a Q r) r := by
  have hd : Continuous (delta M a Q) := by unfold delta; fun_prop
  have hc : ContinuousOn (fun s => f s / delta M a Q s) (Set.uIcc c r) :=
    hf.continuousOn.div hd.continuousOn h
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (hf.measurable.div hd.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    (hf.continuousAt.div hd.continuousAt (h _ Set.right_mem_uIcc))

/-- Advanced time and azimuth for sign +1, and the inverse shifts for
sign −1. Radius and latitude are unchanged. -/
def translate (M a Q c sign : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  ⟨fun i => x i + sign * primitive M a Q c (numerator a i) (x R₁)⟩

/-- The map leaves the radial and polar arguments of the field profiles fixed. -/
theorem fixed (M a Q c sign : ℝ) (x : SpaceTime 3) :
    translate M a Q c sign x R₁ = x R₁ ∧ translate M a Q c sign x U₂ = x U₂ := by
  simp [translate, primitive, numerator]

/-- Opposite shifts invert each other component by component. -/
theorem undo (M a Q c sign : ℝ) (x : SpaceTime 3) (i : Idx) :
    translate M a Q c (-sign) (translate M a Q c sign x) i = x i := by
  change translate M a Q c sign x i + -sign *
    primitive M a Q c (numerator a i) (translate M a Q c sign x R₁) = _
  rw [(fixed M a Q c sign x).1]
  simp [translate]

/-- The Jacobian of the integrated shifts is the coframe used for
pulling back both tensors. -/
theorem jacobian (h : segment M a Q c (x R₁)) (i j : Idx) :
    ∂_ j (fun z => translate M a Q c 1 z i) x = coframe M a Q x i j := by
  have hc : Continuous (numerator a i) := by
    unfold numerator
    split_ifs <;> fun_prop
  have hd := derivative h hc
  change ∂_ j (fun z : SpaceTime 3 =>
    z i + 1 * primitive M a Q c (numerator a i) (z R₁)) x = _
  simp only [one_mul]
  have df : DifferentiableAt ℝ
      (fun z : SpaceTime 3 => primitive M a Q c (numerator a i) (z R₁)) x :=
    by simpa only [Function.comp_def] using hd.differentiableAt.comp x (differentiableAt_coord R₁ x)
  rw [deriv_add_at j (differentiableAt_coord i x) df, deriv_apply_self,
    deriv_comp_coord _ _ R₁ x hd]
  fin_cases i <;> fin_cases j <;> simp [numerator, coframe]

/-- The difference between the two gauges is an exact one-form on
each overlap component. -/
theorem gauge (hx : Rotating.regular M a Q x) (h : segment M a Q c (x R₁)) (j : Idx) :
    (∑ i, coframe M a Q x i j * potential a Q (translate M a Q c 1 x) i) =
      potential a Q x j +
        ∂_ j (fun z => primitive M a Q c (fun r => -Q*r) (z R₁)) x := by
  have he : potential a Q (translate M a Q c 1 x) = potential a Q x := by
    funext i
    simp only [potential, (fixed M a Q c 1 x).1, (fixed M a Q c 1 x).2]
  rw [he, overlap_potential hx,
    deriv_comp_coord _ _ R₁ x (derivative h (f := fun r => -Q*r) (by fun_prop))]
  by_cases hj : j = R₁ <;> simp [hj, sub_eq_add_neg, neg_div]

/-- Metric pullback evaluated at the transformed point, with the
Jacobian computed from the actual coordinate functions. -/
theorem metric_pullback (hx : Rotating.regular M a Q x) (h : segment M a Q c (x R₁)) :
    pull (fun i j => ∂_ j (fun z => translate M a Q c 1 z i) x)
      (metric M a Q (translate M a Q c 1 x)) = Rotating.metric M a Q x := by
  have he : metric M a Q (translate M a Q c 1 x) = metric M a Q x := by
    simp only [metric, weight, (fixed M a Q c 1 x).1, (fixed M a Q c 1 x).2]
  simp only [jacobian h, he, overlap_metric hx]

/-- The Maxwell field transforms by the same Jacobian, with no
residual gauge term. -/
theorem field_pullback (hx : Rotating.regular M a Q x) (h : segment M a Q c (x R₁)) :
    pull (fun i j => ∂_ j (fun z => translate M a Q c 1 z i) x)
      (field (potential a Q) (translate M a Q c 1 x)) = field (potential a Q) x := by
  have hs : weight a (translate M a Q c 1 x) ≠ 0 := by
    simpa only [weight, (fixed M a Q c 1 x).1, (fixed M a Q c 1 x).2] using hx.1
  have he : field (potential a Q) (translate M a Q c 1 x) = field (potential a Q) x := by
    rw [field_eq Q hs, field_eq Q hx.1]
    simp only [(fixed M a Q c 1 x).1, (fixed M a Q c 1 x).2]
  simp only [jacobian h, he, overlap_field hx]

end PhyslibElectromagnetism.Curved.Ingoing
