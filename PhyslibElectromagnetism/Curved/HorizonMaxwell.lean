/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonDensity
public import PhyslibElectromagnetism.Curved.HorizonPotentials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both Maxwell laws through the bifurcation surface

Use the inverse and the positive volume density of the extended
metric itself. The inner and outer horizon charts have opposite
Jacobian signs, constant throughout each chart, including the
intersection U = V = 0.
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

namespace HorizonField

/-- Positive metric volume factor. -/
def volume (M a h : ℝ) (x : SpaceTime 3) :=
  Real.sqrt (-(Matrix.of (bridge M a h x)).det)

private theorem signed (H : Simple M a Q h) (hx : valid a h x) :
    volume M a h x = |(h^2+a^2)/(h-M)*scale a h x| := by
  rw [volume, determinant H hx, neg_mul, neg_neg, ← mul_pow, Real.sqrt_sq_eq_abs]

private theorem magnetic_analytic (H : Simple M a Q h) (hx : valid a h x) (i : Idx) :
    AnalyticAt ℝ (fun y => magneticGauge M a Q h y i) x := by
  have hu : AnalyticAt ℝ (fun y : SpaceTime 3 => y U₁) x := (Lorentz.Vector.coordCLM U₁).analyticAt x
  have hv : AnalyticAt ℝ (fun y : SpaceTime 3 => y V₀) x := (Lorentz.Vector.coordCLM V₀).analyticAt x
  have hk : AnalyticAt ℝ (fun y : SpaceTime 3 => y Z₂) x := (Lorentz.Vector.coordCLM Z₂).analyticAt x
  have hr : AnalyticAt ℝ (radius h) x := analyticAt_const.add (hu.mul hv)
  have hs : AnalyticAt ℝ (scale a h) x :=
    (hr.pow 2).add (analyticAt_const.mul (hk.pow 2))
  simp only [magneticGauge]
  split_ifs <;> fun_prop (disch := first | exact hx.1 | exact mul_ne_zero H.slope hx.1)

private theorem nearby (hx : valid a h x) : ∀ᶠ y in 𝓝 x, valid a h y := by
  have hs : Continuous (scale a h) := by unfold scale sigma radius offset; fun_prop
  have hu : Continuous (fun y : SpaceTime 3 => 1 - y Z₂ ^ 2) := by fun_prop
  exact (hs.continuousAt.eventually_ne hx.1).and (hu.continuousAt.eventually_ne hx.2)

/-- With either Jacobian sign the true metric flux is the
complementary density of the local magnetic field up to sign. -/
theorem local_flux (H : Simple M a Q h) (hx : valid a h x) (i j : Idx) :
    flux (volume M a h) (inverse M a h) (field (gaugeField M a Q h)) x i j =
    let z := complement (field (magneticGauge M a Q h) x) i j
    if M < h then z else -z := by
  rw [flux, signed H hx, electric_curl H hx, magnetic_curl H hx]
  have hs : 0 ≤ scale a h x := by unfold scale sigma; positivity
  dsimp only
  split
  next ht => rw [abs_of_nonneg (mul_nonneg
    (div_nonneg (by positivity) (sub_nonneg.mpr ht.le)) hs), recover H hx]
  next ht => rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt ht))) hs),
    neg_mul, recover H hx]

/-- Maxwell's equations with zero four-current at every regular
latitude point of a simple horizon chart, including U = V = 0. -/
theorem maxwell (H : Simple M a Q h) (hx : valid a h x) :
    closed (field (gaugeField M a Q h)) x ∧
    ∀ j, divergence (flux (volume M a h) (inverse M a h) (field (gaugeField M a Q h))) x j = 0 := by
  refine ⟨bianchi fun i => (analytic H hx i i).2.contDiffAt, ?_⟩
  intro j
  have hc := conserved (field_skew (magneticGauge M a Q h))
    (bianchi fun i => (magnetic_analytic H hx i).contDiffAt) j
  unfold divergence at hc ⊢
  simp_rw [fun i => deriv_congr_nhds i ((nearby hx).mono fun _ hy => local_flux H hy i j)]
  by_cases ht : M < h
  · simpa only [ite_eq_left ht] using hc
  · simp only [ite_eq_right ht, deriv_neg_at, Finset.sum_neg_distrib, hc, neg_zero]

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
