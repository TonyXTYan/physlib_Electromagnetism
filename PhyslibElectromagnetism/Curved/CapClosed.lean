/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CapProfiles
import PhyslibElectromagnetism.Curved.HodgeSphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure of the dual Maxwell field in the polar disk

Work directly in (V,U,X,Y) on the open disk Z = 1−X²−Y² > 0.
The only denominators in the six independent dual components are
powers of Σ, the simple-root factor and √Z. Extracting a common
denominator allows the four exterior equations to be checked even
at X = Y = 0 and at the bifurcation sphere.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal.HorizonField
open SpaceTime Rotating Filter
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "X₂" => (Sum.inr 1 : Idx)
local notation "Y₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

set_option maxHeartbeats 15000000
set_option maxRecDepth 5000

private def num (M a Q h : ℝ) (x : SpaceTime 3) :=
  let r := radius h x
  let Z := heightSq x
  let A := Q * (r^2-a^2*Z)
  let B := Z * (2*a*Q*r)
  let d := h-M
  skew (-(h^2+a^2*Z)*B)
    (a*(r+h)*x U₁*A*x X₂ + d*a*x U₁*B*x Y₃)
    (a*(r+h)*x U₁*A*x Y₃ - d*a*x U₁*B*x X₂)
    (d*a*x V₀*B*x Y₃) (-d*a*x V₀*B*x X₂) (-d*(r^2+a^2)*A)

private def den (M a h : ℝ) (x : SpaceTime 3) :=
  (h-M) * axisScale a h x ^ 2 * Real.sqrt (heightSq x)

private theorem quotient (H : Simple M a Q h) (hx : diskValid a h x) (i j : Idx) :
    capDual M a Q h x i j = num M a Q h x i j / den M a h x := by
  have hd := H.slope
  have hs := hx.2
  have hz := (Real.sqrt_pos.mpr hx.1).ne'
  have he : axisScale a h x - x U₁ * x V₀ * (radius h x + h) =
      h^2+a^2*heightSq x := by unfold axisScale radius offset; ring
  unfold capDual scaledDual disc cap num eCap bCap den
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [skew] <;> field_simp <;> ring

private theorem sq (i : Idx) {f : SpaceTime 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    ∂_ i (fun y => f y ^ 2) x = 2 * f x * ∂_ i f x := by
  simp only [pow_two, deriv_mul_at i hf hf]
  ring

private theorem z_diff (x : SpaceTime 3) : DifferentiableAt ℝ heightSq x := by
  unfold heightSq diskSq
  fun_prop

private theorem s_diff (a h : ℝ) (x : SpaceTime 3) : DifferentiableAt ℝ (axisScale a h) x := by
  unfold axisScale radius offset heightSq diskSq
  fun_prop

private theorem num_diff (M a Q h : ℝ) (i j : Idx) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y => num M a Q h y i j) x := by
  unfold num skew
  dsimp only
  unfold radius offset heightSq diskSq
  split_ifs <;> fun_prop

private theorem slot (H : Simple M a Q h) (hx : diskValid a h x) (i j k : Idx) :
    ∂_ i (fun y => capDual M a Q h y j k) x =
    (2 * heightSq x * axisScale a h x * ∂_ i (fun y => num M a Q h y j k) x -
      num M a Q h x j k * (4 * heightSq x * ∂_ i (axisScale a h) x +
        axisScale a h x * ∂_ i heightSq x)) /
      (2 * heightSq x * axisScale a h x * den M a h x) := by
  have hd := H.slope
  have hs := hx.2
  have hz := hx.1
  have ht := (Real.sqrt_pos.mpr hz).ne'
  have hu := s_diff a h x
  have hv := z_diff x
  have he : (fun y => capDual M a Q h y j k) =ᶠ[𝓝 x]
      (fun y => num M a Q h y j k / den M a h y) :=
    ((hv.continuousAt.eventually (lt_mem_nhds hz)).and
      (hu.continuousAt.eventually_ne hs)).mono (fun _ hy => quotient H hy j k)
  have hr : DifferentiableAt ℝ (fun y => Real.sqrt (heightSq y)) x := hv.sqrt hz.ne'
  have hh : ∂_ i (fun y => Real.sqrt (heightSq y)) x =
      (1 / (2*Real.sqrt (heightSq x))) * ∂_ i heightSq x := by
    rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, (hv.hasFDerivAt.sqrt hz.ne').fderiv]
    rfl
  have hs2 : DifferentiableAt ℝ (fun y => axisScale a h y ^ 2) x := hu.pow 2
  have hd2 : DifferentiableAt ℝ (fun y => (h-M)*axisScale a h y ^ 2) x :=
    (differentiableAt_const (h-M)).mul hs2
  have dd : DifferentiableAt ℝ (den M a h) x :=
    hd2.mul hr
  have hn : den M a h x ≠ 0 := mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hs)) ht
  rw [deriv_congr_nhds _ he, deriv_div_at _ (num_diff M a Q h j k x) dd hn]
  unfold den
  rw [deriv_mul_at i hd2 hr,
    hh, deriv_const_mul_at i _ hs2, sq i hu]
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

/-- The dual two-form satisfies the source-free equation in the whole open disk. -/
theorem cap_closed (H : Simple M a Q h) (hx : diskValid a h x) :
    closed (capDual M a Q h) x := by
  have hk (y : SpaceTime 3) (i j : Idx) : capDual M a Q h y i j = -capDual M a Q h y j i := by
    unfold capDual scaledDual disc cap skew
    ring
  apply (SphericalWave.closed_iff hk).mpr
  intro j
  fin_cases j <;> simp only [exterior, Slice.curl3, Slice.div3, Fin.sum_univ_three]
  all_goals
    unfold Slice.axial
    try unfold Slice.electric
    simp [Slice.time, Slice.space, slot H hx]
  all_goals
    simp only [← neg_div, ← add_div, ← sub_div]
    apply (div_eq_zero_iff).2
    left
    unfold num axisScale heightSq
    simp [skew, radius, offset, diskSq]
    simp (disch := first | assumption | fun_prop) only
      [deriv_mul_at, deriv_neg_at, deriv_add_at, deriv_sub_at, sq, deriv_const_at, deriv_apply_self]
    simp
    ring

end PhyslibElectromagnetism.Curved.Kruskal.HorizonField
