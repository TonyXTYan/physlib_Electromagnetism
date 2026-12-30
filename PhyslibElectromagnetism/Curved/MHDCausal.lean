/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Causality of the three-dimensional principal system

Complete squares in the symmetrised energy current on both sides
of the light cone. This works in all orientations, including field
directions parallel and transverse to the spatial normal, without
selecting a basis of characteristic eigenvectors.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

variable {U : Background} {n : Vec} {A : Amplitude} {σ : ℝ}

private theorem nn (v : Vec) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

private theorem pos {v : Vec} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (nn v) (Ne.symm (mt dotProduct_self_eq_zero.mp h))

/-- Positive definiteness of the symmetrised time form. -/
theorem energy_pos (U : Background) (ha : Active A) : 0 < energy U A A := by
  have hk := U.positive
  have hw := hk.trans U.causal
  have hv := nn A.v
  have hb := nn A.b
  have hm := nn (A.v ⨯₃ U.B)
  unfold energy
  rw [← sq A.p, ← sq A.s]
  rcases ha with h | h | h | h
  · have hp := sq_pos_of_ne_zero h
    positivity
  · have hp := pos h
    positivity
  · have hp := pos h
    positivity
  · have hp := sq_pos_of_ne_zero h
    positivity

private theorem along (hn : n ⬝ᵥ n = 1) (v : Vec) : (n ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
  have h := nn (n ⨯₃ v)
  rw [cross_dot_cross, hn, dotProduct_comm v n] at h
  linarith

private theorem bound (hn : n ⬝ᵥ n = 1) (v B : Vec) :
    induction n v B ⬝ᵥ induction n v B ≤ (v ⨯₃ B) ⬝ᵥ (v ⨯₃ B) := by
  have he : induction n v B = (v ⨯₃ B) ⨯₃ n := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm v n, dotProduct_comm B n]
    rfl
  rw [he, cross_dot_cross, hn, dotProduct_comm n (v ⨯₃ B)]
  linarith [sq_nonneg ((v ⨯₃ B) ⬝ᵥ n)]

private theorem em (hn : n ⬝ᵥ n = 1) (v B b : Vec) (r : ℝ) (hr : r^2 = 1) :
    0 ≤ ((v ⨯₃ B) ⬝ᵥ (v ⨯₃ B) + b ⬝ᵥ b - 2*r*(b ⬝ᵥ induction n v B)) / (4*π) := by
  apply div_nonneg _ (by positivity)
  let c := induction n v B
  have h := nn (b - r • c)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm c b] at h
  simp only [smul_eq_mul] at h
  have he : r * (r * (c ⬝ᵥ c)) = c ⬝ᵥ c := by rw [← mul_assoc, ← sq, hr, one_mul]
  change 0 ≤ (v ⨯₃ B) ⬝ᵥ (v ⨯₃ B) + b ⬝ᵥ b - 2*r*(b ⬝ᵥ c)
  linarith [show c ⬝ᵥ c ≤ _ from bound hn v B]

private theorem fluid (U : Background) (hn : n ⬝ᵥ n = 1) {v : Vec} (hv : v ≠ 0)
    (p r : ℝ) (hr : r^2 = 1) :
    0 < p * p / U.k + U.w * (v ⬝ᵥ v) - 2*r*p*(n ⬝ᵥ v) := by
  have hk := U.positive
  have h₁ := mul_pos (sub_pos.mpr U.causal) (pos hv)
  have h₂ := mul_le_mul_of_nonneg_left (along hn v) hk.le
  have h₃ : 0 ≤ p*p/U.k + U.k*(n ⬝ᵥ v)^2 - 2*r*p*(n ⬝ᵥ v) := by
    have he : p*p/U.k + U.k*(n ⬝ᵥ v)^2 - 2*r*p*(n ⬝ᵥ v) =
        (p-r*U.k*(n ⬝ᵥ v))^2/U.k := by
      field_simp
      linear_combination -(U.k^2*(n ⬝ᵥ v)^2) * hr
    rw [he]
    positivity
  linarith

/-- The symmetrised current is strictly timelike for every nonzero
perturbation and every unit spatial direction. -/
theorem timelike (U : Background) (hn : n ⬝ᵥ n = 1) (ha : Active A) :
    |transport U n A A| < energy U A A := by
  by_cases hv : A.v = 0
  · have ht : transport U n A A = 0 := by
      simp [transport, hv, show induction n 0 U.B = 0 by
        funext i; simp [induction]]
    rw [ht, abs_zero]
    exact energy_pos _ ha
  have hh (r : ℝ) (hr : r^2 = 1) :
      0 < energy U A A - r * transport U n A A := by
    have h₁ := fluid U hn hv A.p r hr
    have h₂ := em hn A.v U.B A.b r hr
    unfold energy transport
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith [sq_nonneg A.s]
  exact abs_lt.mpr ⟨by linarith [hh (-1) (by norm_num)], by linarith [hh 1 (by norm_num)]⟩

/-- Every real characteristic mode of this constrained rest-frame
system is strictly subluminal, including the entropy and Alfvén sectors. -/
theorem Mode.subluminal (h : Mode U n A σ) (hn : n ⬝ᵥ n = 1) (ha : Active A) :
    |σ| < 1 := by
  have hp := energy_pos U ha
  have ht := timelike U hn ha
  rw [← h.test A, abs_mul, abs_of_pos hp] at ht
  exact (mul_lt_mul_iff_left₀ hp).mp (by rwa [one_mul])


end PhyslibElectromagnetism.Curved.MHD
