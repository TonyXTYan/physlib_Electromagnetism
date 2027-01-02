/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CapHodge
public import PhyslibElectromagnetism.Curved.CapPotential
public import PhyslibElectromagnetism.Curved.HorizonDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxwell flux at the rotation axis

The projected area element has the magnitude 1/√Z, where Z is
height squared. Projection and the signed radial Jacobian together
determine the sign of the complementary density.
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

/-- Inverse metric in polar disk coordinates. -/
def diskInverse (M a h : ℝ) (x : SpaceTime 3) : Tensor := entries (Matrix.of (diskMetric M a h x))⁻¹

/-- Volume element on the disk including the axis. -/
def diskVolume (M a h : ℝ) (x : SpaceTime 3) :=
  Real.sqrt (-(Matrix.of (diskMetric M a h x)).det)

private theorem recover_disk (H : Simple M a Q h) (hx : diskValid a h x) (i j : Idx) :
    -((h^2+a^2)/(h-M)*axisScale a h x) *
      raise (diskInverse M a h x) (field (diskGauge M a Q h) x) i j =
      complement (scaledDual M a Q h x) i j := by
  have e := congrFun (congrFun (undo _ (complement (scaledDual M a Q h x))
    (disk_regular H hx).1.ne) i) j
  refine Eq.trans ?_ e
  rw [cap_curl H hx]
  unfold diskInverse
  conv_rhs => rw [raise]
  conv_lhs => rw [raise]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [disk_lower H hx]
    ring

private theorem scaled (M a Q h : ℝ) (x : SpaceTime 3) (i j : Idx) :
    complement (capDual M a Q h x) i j =
    complement (scaledDual M a Q h x) i j / Real.sqrt (heightSq x) := by
  rcases i with t|k <;> rcases j with t|l <;>
    simp [complement,capDual,neg_div]
  split_ifs <;> simp [neg_div]

/-- Metric flux in the cap is the dual complementary density
with a sign fixed by the choice of root. -/
theorem disk_flux (H : Simple M a Q h) (hx : diskValid a h x) (i j : Idx) :
    flux (diskVolume M a h) (diskInverse M a h) (field (diskGauge M a Q h)) x i j =
    let z := complement (capDual M a Q h x) i j
    if M < h then -z else z := by
  have hs : 0 ≤ axisScale a h x := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hx.1.le)
  rw [flux, diskVolume, disk_determinant H hx, ← neg_div, neg_mul, neg_neg, ← mul_pow,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, div_mul_eq_mul_div, scaled, ← recover_disk H hx]
  dsimp only
  split
  next ht =>
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht.le)) hs)]
    ring
  next ht =>
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt ht))) hs)]

/-- Closure of the local dual gives all four metric divergence
equations, with no coordinate exclusion at the rotation axis. -/
theorem disk_divergence (H : Simple M a Q h) (hx : diskValid a h x)
    (hc : closed (capDual M a Q h) x) (j : Idx) :
    divergence (flux (diskVolume M a h) (diskInverse M a h) (field (diskGauge M a Q h))) x j = 0 := by
  have hZ : Continuous heightSq := by unfold heightSq diskSq; fun_prop
  have hs : Continuous (axisScale a h) := by unfold axisScale radius offset; fun_prop
  have hn : ∀ᶠ y in 𝓝 x, diskValid a h y :=
    (continuousAt_const.eventually_lt hZ.continuousAt hx.1).and (hs.continuousAt.eventually_ne hx.2)
  have hk (y : SpaceTime 3) (i j : Idx) : capDual M a Q h y i j = -capDual M a Q h y j i := by
    unfold capDual
    rw [← neg_div]
    exact congrArg (fun c => c / Real.sqrt (heightSq y)) (neg_sub _ _).symm
  have he := conserved hk hc j
  unfold divergence at he ⊢
  simp_rw [fun i => deriv_congr_nhds i (hn.mono fun _ hy => disk_flux H hy i j)]
  by_cases ht : M < h
  · simp only [ite_eq_left ht, deriv_neg_at, Finset.sum_neg_distrib, he, neg_zero]
  · simpa only [ite_eq_right ht] using he

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
