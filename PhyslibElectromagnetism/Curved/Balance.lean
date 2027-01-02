/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stress, energy and momentum balance

For the mixed tensor density the derivative of the geometry enters only
through the constitutive map F ↦ √(−g) F raised. Retaining that term
allows for a time-dependent background. In a cyclic coordinate it
vanishes and the field loses precisely the Lorentz force on the sources.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved

open SpaceTime
open scoped SpaceTime

/-- Scaled mixed stress density 4π w Tⁱⱼ, with H = w F raised. -/
def mixed (H F : Tensor) (i j : Idx) : ℝ :=
  (∑ k, H i k * F j k) - if i = j then (∑ a, ∑ b, H a b * F a b) / 4 else 0

/-- Maxwell's mixed stress is trace free in four dimensions. -/
theorem traceless (H F : Tensor) : ∑ i, mixed H F i i = 0 := by
  simp [mixed, Finset.sum_sub_distrib, Idx, Fintype.card_sum]
  ring

/-- The mixed density agrees with the stress tensor obtained from the
metric variation, for a symmetric inverse metric gi with gi g = 1. -/
theorem mixed_stress (w : ℝ) (g gi F : Tensor) (i j : Idx)
    (hs : ∀ a b, gi a b = gi b a) (hinv : ∀ a b, (∑ c, gi a c * g c b) = if a = b then 1 else 0) :
    mixed (fun a b => w * raise gi F a b) F i j =
    4 * Real.pi * w * ∑ k, gi i k * stress g gi F k j := by
  have ht : (∑ a, ∑ b, w * raise gi F a b * F a b) = w * invariant gi F := by
    simp only [invariant, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : (∑ k, w * raise gi F i k * F j k) =
      w * ∑ a, gi i a * ∑ b, ∑ k, F a b * gi b k * F j k := by
    simp only [raise, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by rw [hs k b]; ring
  rw [mixed, h1, ht]
  have h2 : (if i = j then w * invariant gi F / 4 else 0) =
      w * ((∑ k, gi i k * g k j) * invariant gi F / 4) := by
    rw [hinv]
    split <;> ring
  rw [h2]
  unfold stress
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

variable {F H : SpaceTime 3 → Tensor} {x : SpaceTime 3}

private theorem cyclic_sum (hc : closed F x) (hs : ∀ y i j, F y i j = -F y j i)
    (hH : ∀ i k, H x i k = -H x k i) (j : Idx) :
    2 * (∑ i, ∑ k, H x i k * ∂_ i (fun y => F y j k) x) =
    ∑ i, ∑ k, H x i k * ∂_ j (fun y => F y i k) x := by
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have he := hc i j k
  rw [show (fun y => F y k i) = (fun y => -F y i k) from funext fun y => hs y k i,
    show (fun y => F y i j) = (fun y => -F y j i) from funext fun y => hs y i j,
    deriv_neg_at, deriv_neg_at] at he
  rw [hH k i, show ∂_ j (fun y => F y i k) x =
      ∂_ i (fun y => F y j k) x - ∂_ k (fun y => F y j i) x by linarith]
  ring

/-- Coordinate work of the geometry on the mixed stress density.
H and F must be differentiated separately in nonstationary coordinates. -/
def geometryWork (H F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) : ℝ :=
  ((∑ i, ∑ k, H x i k * ∂_ j (fun y => F y i k) x) -
    (∑ i, ∑ k, ∂_ j (fun y => H y i k) x * F x i k)) / 4

/-- Product rule and the homogeneous equation give all four local balance
laws for smooth two-forms and their antisymmetric flux densities. -/
theorem balance (hc : closed F x) (hs : ∀ y i j, F y i j = -F y j i)
    (hH : ∀ i k, H x i k = -H x k i)
    (df : ∀ i k, DifferentiableAt ℝ (fun y => F y i k) x)
    (dh : ∀ i k, DifferentiableAt ℝ (fun y => H y i k) x) (j : Idx) :
    divergence (fun y => mixed (H y) (F y)) x j =
      (∑ k, divergence H x k * F x j k) + geometryWork H F x j := by
  let C (i j : Idx) (y : SpaceTime 3) := ∑ k, H y i k * F y j k
  let P (y : SpaceTime 3) := ∑ i, C i i y
  have dc (i j : Idx) : DifferentiableAt ℝ (C i j) x :=
    DifferentiableAt.fun_sum fun k _ => (dh i k).mul (df j k)
  have dp : DifferentiableAt ℝ P x := DifferentiableAt.fun_sum fun i _ => dc i i
  have h1 (i : Idx) : ∂_ i (fun y => mixed (H y) (F y) i j) x =
      ∂_ i (C i j) x - if i = j then (4 : ℝ)⁻¹ * ∂_ j P x else 0 := by
    by_cases hij : i = j
    · subst i
      change ∂_ j (fun y => C j j y - if j = j then P y / 4 else 0) x = _
      simp only [ite_true, div_eq_inv_mul, deriv_sub_at j (dc j j) (dp.const_mul _),
        deriv_const_mul_at j _ dp]
    · simp [mixed, hij, C]
  have h2 (a i k : Idx) : ∂_ a (C i k) x =
      ∑ b, (∂_ a (fun y => H y i b) x * F x k b +
        H x i b * ∂_ a (fun y => F y k b) x) := by
    unfold C
    rw [deriv_sum_at a (fun b y => H y i b * F y k b) (fun b => (dh i b).mul (df k b))]
    exact Finset.sum_congr rfl fun b _ => deriv_mul_at a (dh i b) (df k b)
  have hp : ∂_ j P x = ∑ i, ∂_ j (C i i) x :=
    deriv_sum_at j (fun i => C i i) (fun i => dc i i)
  unfold divergence geometryWork
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hp, h2, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i => ∂_ i (fun y => H y i k) x * F x j k),
    ← cyclic_sum hc hs hH j]
  ring

/-- Energy and momentum exchange from the action. For a force-free current
only the coordinate work term remains. All terms use the same event x. -/
theorem balance_of_action {U : Set (SpaceTime 3)} {w : SpaceTime 3 → ℝ}
    {gi : SpaceTime 3 → Tensor} {A J : SpaceTime 3 → Form}
    (hr : RegularAction U w gi (field A) J) (ha : stationary U w gi (field A) J)
    (hx : x ∈ U) (hd : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x) (j : Idx) :
    let F := field A
    let H := flux w gi F
    divergence (fun y => mixed (H y) (F y)) x j =
      -(4 * Real.pi) * w x * (∑ k, F x j k * J x k) + geometryWork H F x j := by
  let H := flux w gi (field A)
  have hH (i k : Idx) : H x i k = -H x k i := by
    unfold H flux
    rw [raise_skew _ _ (hr.skew x) i k, mul_neg]
  have df (i k : Idx) : DifferentiableAt ℝ (fun y => field A y i k) x :=
    (deriv_differentiableAt i (hd k)).sub (deriv_differentiableAt k (hd i))
  dsimp only
  rw [balance (bianchi hd) hr.skew hH df (fun i k => (hr.density i k x hx).differentiableAt
    one_ne_zero) j, Finset.mul_sum, add_left_inj]
  exact Finset.sum_congr rfl fun k _ => by
    rw [(stationary_iff hr).mp ha x hx k]
    ring

/-- In a cyclic coordinate the work of the geometry vanishes. It suffices
that the first derivatives of the inverse metric and volume in that
coordinate vanish at the event. Other coordinate dependence is allowed. -/
theorem cyclic_work {w : SpaceTime 3 → ℝ} {gi : SpaceTime 3 → Tensor} (j : Idx)
    (hs : ∀ i k, gi x i k = gi x k i)
    (df : ∀ i k, DifferentiableAt ℝ (fun y => F y i k) x)
    (dg : ∀ i k, DifferentiableAt ℝ (fun y => gi y i k) x)
    (dw : DifferentiableAt ℝ w x) (hw : ∂_ j w x = 0)
    (hg : ∀ i k, ∂_ j (fun y => gi y i k) x = 0) :
    geometryWork (flux w gi F) F x j = 0 := by
  let D : Tensor := fun a b => ∂_ j (fun y => F y a b) x
  have hd (i k : Idx) : ∂_ j (fun y => flux w gi F y i k) x =
      w x * raise (gi x) D i k := by
    let p (a b : Idx) (y : SpaceTime 3) := gi y i a * gi y k b * F y a b
    have hp (a b : Idx) : DifferentiableAt ℝ (p a b) x :=
      ((dg i a).mul (dg k b)).mul (df a b)
    have ht (a : Idx) : DifferentiableAt ℝ (fun y => ∑ b, p a b y) x :=
      DifferentiableAt.fun_sum fun b _ => hp a b
    have ht' : DifferentiableAt ℝ (fun y => ∑ a, ∑ b, p a b y) x :=
      DifferentiableAt.fun_sum fun a _ => ht a
    change ∂_ j (fun y => w y * ∑ a, ∑ b, p a b y) x = _
    rw [deriv_mul_at j dw ht', hw, zero_mul, zero_add,
      deriv_sum_at j (fun a y => ∑ b, p a b y) ht]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [deriv_sum_at j (p a) (hp a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold p
    rw [deriv_mul_at (f := fun y => gi y i a * gi y k b) j ((dg i a).mul (dg k b)) (df a b),
      deriv_mul_at j (dg i a) (dg k b), hg, hg]
    simp [D]
  unfold geometryWork
  apply (div_eq_zero_iff.mpr ∘ Or.inl)
  apply sub_eq_zero.mpr
  let L (P G : Tensor) (a b : Idx × Idx) :=
    w x * (gi x a.1 b.1 * gi x a.2 b.2 * P b.1 b.2) * G a.1 a.2
  have expand (P G : Tensor) :
      (∑ i, ∑ k, w x * raise (gi x) P i k * G i k) = ∑ a, ∑ b, L P G a b := by
    simp only [raise, Fintype.sum_prod_type, L, Finset.mul_sum, Finset.sum_mul]
  simp only [hd]
  change (∑ i, ∑ k, w x * raise (gi x) (F x) i k * D i k) = _
  rw [expand, expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  unfold L
  rw [hs a.1 b.1, hs a.2 b.2]
  ring

end PhyslibElectromagnetism.Curved
