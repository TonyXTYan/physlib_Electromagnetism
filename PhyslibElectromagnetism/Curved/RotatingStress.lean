/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Rotating
public import PhyslibElectromagnetism.Curved.Balance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Kerr–Newman electromagnetic stress in the cosine chart

Use the potential and inverse metric of `Curved.Rotating`, with coordinates
(t,r,u,φ), u = cos θ, signature (−,+,+,+), Gaussian electromagnetic units
and G = c = 1. The independent electromagnetic calculation fixes the source
that the Ricci tensor must match. On a regular chart, Σ, Δ and 1−u² are
nonzero. For example r = 4, M = Q = a = 1 and u = 0 meet these conditions.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Rotating

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

/-- Covariant Kerr–Newman metric in the cosine chart. -/
def metric (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block ((a^2*Y-D)/S) (-a*Y*(B-D)/S) (Y*(B^2-a^2*D*Y)/S) (S/D) (S/Y)

/-- Covariant Ricci components required by the electromagnetic source
in Einstein's equations with zero cosmological constant. -/
def ricciTarget (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block (Q^2*(D+a^2*Y)/S^3) (-Q^2*a*Y*(D+B)/S^3)
    (Q^2*Y*(B^2+a^2*D*Y)/S^3) (-Q^2/(S*D)) (Q^2/(S*Y))

variable {M a Q : ℝ} {x : SpaceTime 3}

private theorem sum_chart (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f R₁ + f U₂ + f P₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

private theorem block_symm (tt tp pp rr uu : ℝ) (i j : Idx) :
    block tt tp pp rr uu i j = block tt tp pp rr uu j i := by
  fin_cases i <;> fin_cases j <;> simp [block]

/-- Symmetry of the covariant components, including the tφ entry. -/
theorem metric_symm (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    metric M a Q x i j = metric M a Q x j i := block_symm _ _ _ _ _ i j

/-- Symmetry of the contravariant components. -/
theorem inverse_symm (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    inverse M a Q x i j = inverse M a Q x j i := block_symm _ _ _ _ _ i j

private theorem block_mul {tt tp pp rr uu A B C D E : ℝ}
    (h1 : A*tt + B*tp = 1) (h2 : A*tp + B*pp = 0)
    (h3 : B*tt + C*tp = 0) (h4 : B*tp + C*pp = 1) (h5 : D*rr = 1) (h6 : E*uu = 1)
    (i j : Idx) :
    (∑ k, block A B C D E i k * block tt tp pp rr uu k j) = if i = j then 1 else 0 := by
  rw [sum_chart]
  fin_cases i <;> fin_cases j <;> simp [block, h1, h2, h3, h4, h5, h6]

private theorem block_inverse (S D Y B a : ℝ) (hS : S ≠ 0) (hd : D ≠ 0)
    (hy : Y ≠ 0) (he : S = B - a^2*Y) (i j : Idx) :
    (∑ k, block (-(B^2-a^2*D*Y)/(S*D)) (-a*(B-D)/(S*D)) ((D-a^2*Y)/(S*D*Y)) (D/S) (Y/S) i k *
      block ((a^2*Y-D)/S) (-a*Y*(B-D)/S) (Y*(B^2-a^2*D*Y)/S) (S/D) (S/Y) k j) =
        if i = j then 1 else 0 := by
  apply block_mul
  all_goals field_simp
  all_goals rw [he]
  all_goals ring

/-- Inverse metric identity throughout the regular chart, including a
regular stationary limit surface. No division by gₜₜ occurs. -/
theorem metric_inverse (hx : regular M a Q x) (i j : Idx) :
    (∑ k, inverse M a Q x i k * metric M a Q x k j) = if i = j then 1 else 0 :=
  block_inverse (weight a x) (delta M a Q (x R₁)) (1-x U₂^2) (x R₁^2+a^2) a
    hx.1 hx.2.1 hx.2.2 (by unfold weight sigma; ring) i j

/-- The inverse also contracts in the opposite order. -/
theorem inverse_metric (hx : regular M a Q x) (i j : Idx) :
    (∑ k, metric M a Q x i k * inverse M a Q x k j) = if i = j then 1 else 0 := by
  rw [show (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) by simp [eq_comm],
    ← metric_inverse hx j i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [metric_symm M a Q x i k, inverse_symm M a Q x k j, mul_comm]

/-- The full inverse-metric contraction of Maxwell stress vanishes for
every field, hence in particular for the Kerr–Newman potential. -/
theorem stress_trace (hx : regular M a Q x) (F : Tensor) :
    (∑ i, ∑ j, inverse M a Q x i j * stress (metric M a Q x) (inverse M a Q x) F i j) = 0 := by
  have h := traceless (fun i j => 1 * raise (inverse M a Q x) F i j) F
  simp_rw [fun i => mixed_stress 1 (metric M a Q x) (inverse M a Q x) F i i
    (inverse_symm M a Q x) (metric_inverse hx)] at h
  rw [← Finset.mul_sum] at h
  have z := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_) z
  rw [inverse_symm M a Q x i j]

/-- The radial electric and magnetic profiles satisfy E²+B² = Q²/Σ². -/
theorem profile_norm (Q : ℝ) (h : weight a x ≠ 0) :
    electric a Q (x R₁) (x U₂) ^ 2 + magnetic a Q (x R₁) (x U₂) ^ 2 =
      Q^2 / weight a x ^ 2 := by
  unfold weight sigma at h
  unfold weight electric magnetic sigma
  field_simp
  ring

-- The explicitly mixed tensor is not symmetric in the coordinate basis.
-- Both off-diagonal entries matter when lowering the first index.
/-- Common shape of the mixed stress density for the electric and magnetic profiles. -/
def shape (a B Y : ℝ) (i j : Idx) :=
  if i = T₀ then if j = T₀ then -(B+a^2*Y) else if j = P₃ then 2*a*B*Y else 0
  else if i = P₃ then if j = T₀ then -2*a else if j = P₃ then B+a^2*Y else 0
  else if i = R₁ ∧ j = R₁ then -(B-a^2*Y) else if i = U₂ ∧ j = U₂ then B-a^2*Y else 0

/-- The mixed stress density of the aligned two-form is independent of Δ. -/
theorem mixed_profile (a B Y f b : ℝ) (i j : Idx) :
    2 * Curved.mixed (Rotating.mixed (-B*f) (-a*Y*b) (-a*f) (-b))
      (Rotating.mixed f (a*b) (-a*Y*f) (-B*b)) i j = (f^2+b^2) * shape a B Y i j := by
  simp only [Curved.mixed, sum_chart]
  simp [Rotating.mixed, entries]
  fin_cases i <;> fin_cases j <;> simp [shape] <;> ring

private theorem lower_profile (S D Y B a Q : ℝ) (hS : S ≠ 0) (hd : D ≠ 0)
    (hy : Y ≠ 0) (he : S = B - a^2*Y) (i j : Idx) :
    (∑ k, block ((a^2*Y-D)/S) (-a*Y*(B-D)/S) (Y*(B^2-a^2*D*Y)/S) (S/D) (S/Y) i k *
      (Q^2/S^2 * shape a B Y k j)) =
      S * block (Q^2*(D+a^2*Y)/S^3) (-Q^2*a*Y*(D+B)/S^3)
        (Q^2*Y*(B^2+a^2*D*Y)/S^3) (-Q^2/(S*D)) (Q^2/(S*Y)) i j := by
  rw [sum_chart]
  fin_cases i <;> fin_cases j <;> simp [block, shape] <;> field_simp
  all_goals rw [he]
  all_goals ring

private theorem lower_mixed (hx : regular M a Q x) (i j : Idx) :
    (∑ k, metric M a Q x i k *
      (2 * Curved.mixed (flux (weight a) (inverse M a Q) (field (potential a Q)) x)
        (field (potential a Q) x) k j)) = weight a x * ricciTarget M a Q x i j := by
  rw [density hx, field_eq Q hx.1]
  simp_rw [mixed_profile, profile_norm Q hx.1]
  exact lower_profile (weight a x) (delta M a Q (x R₁)) (1-x U₂^2) (x R₁^2+a^2) a Q
    hx.1 hx.2.1 hx.2.2 (by unfold weight sigma; ring) i j

/-- Lowering the mixed stress density recovers the covariant source
for any symmetric inverse metric with both contraction identities. -/
theorem lower_mixed_stress (w : ℝ) (g gi F : Tensor)
    (hs : ∀ i j, gi i j = gi j i)
    (hgi : ∀ i j, (∑ k, g i k * gi k j) = if i = j then 1 else 0)
    (hig : ∀ i j, (∑ k, gi i k * g k j) = if i = j then 1 else 0) (i j : Idx) :
    (∑ k, g i k * (2 * Curved.mixed
      (fun m n => w * raise gi F m n) F k j)) =
    w * (8 * Real.pi * stress g gi F i j) := by
  let T := stress g gi F
  have h : (∑ k, g i k * ∑ l, gi k l * T l j) = T i j := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hgi]
    simp
  simp_rw [fun k => mixed_stress w g gi F k j
    hs hig]
  calc
    _ = w * (8 * Real.pi *
        (∑ k, g i k * ∑ l, gi k l * T l j)) := by
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp [T]; ring
    _ = _ := by rw [h]

/-- All covariant components of the source, calculated from dA and the
inverse metric. This includes the energy flux associated with the tφ
component. The result needs no gravitational field equation. -/
theorem stress_eq (hx : regular M a Q x) (i j : Idx) :
    8 * Real.pi * stress (metric M a Q x) (inverse M a Q x) (field (potential a Q) x) i j =
      ricciTarget M a Q x i j := by
  apply mul_left_cancel₀ hx.1
  rw [← lower_mixed_stress _ _ _ _ (inverse_symm M a Q x) (inverse_metric hx) (metric_inverse hx)]
  exact lower_mixed hx i j

/-- Vanishing scalar curvature required by this electromagnetic source. -/
theorem ricciTarget_trace (hx : regular M a Q x) :
    (∑ i, ∑ j, inverse M a Q x i j * ricciTarget M a Q x i j) = 0 := by
  simp_rw [← stress_eq hx, mul_left_comm (inverse M a Q x _ _) (8 * Real.pi)]
  simp_rw [← Finset.mul_sum, stress_trace hx, mul_zero]

end PhyslibElectromagnetism.Curved.Rotating
