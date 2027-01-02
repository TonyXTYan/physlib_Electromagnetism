/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalAtlas
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Kerr–Newman horizon shifts

For M² = a² + Q² the stationary time has a first-order pole as well
as a logarithm. Use alternating advanced and time-reversed advanced
charts with signs of the potential reversed. The shift between them
is an involution on each of the two open radial components. A rescaled
time separates the future and past copies of the degenerate horizon.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

namespace Extremal
open Real

/-- The horizon polynomial has a double zero at M. -/
theorem square (he : M^2 = a^2 + Q^2) (r : ℝ) : delta M a Q r = (r-M)^2 := by
  unfold delta
  linear_combination -he

/-- Extremal tortoise coordinate with a fixed integration constant. -/
def starTime (M a r : ℝ) := r + 2*M*log (r-M) - (M^2+a^2)/(r-M)

/-- Extremal azimuth primitive. -/
def starAngle (M a r : ℝ) := -a/(r-M)

/-- Gauge transformation when the regular time chart is reversed. -/
def starGauge (M Q r : ℝ) := 2*Q*(log (r-M) - M/(r-M))

variable {r : ℝ}

/-- All three shifts have their required derivatives on either side
of the degenerate horizon. -/
theorem slopes (he : M^2 = a^2 + Q^2) (hn : r ≠ M) :
    HasDerivAt (starTime M a) ((r^2+a^2)/delta M a Q r) r ∧
    HasDerivAt (starAngle M a) (a/delta M a Q r) r ∧
    HasDerivAt (starGauge M Q) (2*Q*r/delta M a Q r) r := by
  rw [square he]
  have hd := sub_ne_zero.mpr hn
  have hi := hasDerivAt_id' r
  have hx := hi.sub_const M
  have hl := hx.log hd
  refine ⟨?_,?_,?_⟩
  · apply ((hi.add (hl.const_mul (2*M))).sub ((hasDerivAt_const r (M^2+a^2)).div hx hd)).congr_deriv
    field_simp
    ring
  · apply ((hasDerivAt_const r (-a)).div hx hd).congr_deriv
    ring
  · apply ((hl.sub ((hasDerivAt_const r M).div hx hd)).const_mul (2*Q)).congr_deriv
    field_simp
    ring

/-- Reverse both cyclic coordinates about the two radial primitives. -/
def reflect (M a : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  principal (2*starTime M a (x U₁)-x V₀) (x Z₂)
    (2*starAngle M a (x U₁)-x P₃) (x U₁)

/-- Jacobian of the transition between the two regular time charts. -/
def jac (M a Q r : ℝ) (i j : Idx) :=
  if i = V₀ then if j = V₀ then (-1 : ℝ) else if j = U₁ then 2*(r^2+a^2)/delta M a Q r else 0
  else if i = P₃ then if j = P₃ then -1 else if j = U₁ then 2*a/delta M a Q r else 0
  else if i = j then 1 else 0

/-- The change is analytic on the two components. -/
theorem reflect_analytic (a : ℝ) (hn : x U₁ ≠ M) (i : Idx) :
    AnalyticAt ℝ (fun y => reflect M a y i) x := by
  have hc (j : Idx) : AnalyticAt ℝ (fun z : SpaceTime 3 => z j) x :=
    (Lorentz.Vector.coordCLM j).analyticAt _
  let f := fun y : SpaceTime 3 => y U₁-M
  have hd : AnalyticAt ℝ f x := (hc U₁).sub analyticAt_const
  have he : f x ≠ 0 := sub_ne_zero.mpr hn
  have hl : AnalyticAt ℝ (fun y => log (y U₁-M)) x := by
    rcases lt_or_gt_of_ne he with h|h
    · simpa only [f, Function.comp_def, Pi.neg_apply, Real.log_neg_eq_log] using
        (analyticAt_log (neg_pos.mpr h)).comp (f := -f) (x := x) hd.neg
    · exact (analyticAt_log h).comp (f := f) (x := x) hd
  have hv := hc V₀
  have hu := hc U₁
  have hz := hc Z₂
  have hp := hc P₃
  fin_cases i <;> simp [reflect, principal, starTime, starAngle] <;> fun_prop (disch := exact he)

/-- Continuous expression for (r−M)(v−r*) including r = M. -/
def separator (M a v r : ℝ) :=
  (r-M)*(v-r) - 2*M*((r-M)*log (r-M)) + (M^2+a^2)

/-- Unlike the unscaled tortoise coordinate the separator has a
finite continuous extension to all radii. -/
theorem separator_cont (M a : ℝ) : Continuous (fun z : ℝ × ℝ => separator M a z.1 z.2) := by
  have hc := Real.continuous_mul_log.comp (continuous_snd.sub (continuous_const (y := M))
    (X := ℝ × ℝ))
  unfold separator
  exact (((continuous_snd.sub continuous_const).mul (continuous_fst.sub continuous_snd)).sub
    (continuous_const.mul hc)).add continuous_const

/-- Opposite signs of the separator agree under the transition.
The two limiting values at r = M are distinct for M > 0. -/
theorem separator_flip (a v : ℝ) (hn : r ≠ M) :
    -separator M a (2*starTime M a r-v) r = separator M a v r := by
  have hd := sub_ne_zero.mpr hn
  unfold separator starTime
  field_simp
  ring

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
