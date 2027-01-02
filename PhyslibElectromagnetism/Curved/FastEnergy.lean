/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastClassical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relative energy for the two nonlinear families

For any two classical solutions, including solutions with both families
varying, take the sum of squared differences of the Riemann invariants.
Its flux is causal and its production rate is bounded by the energy
times a constant depending on first spatial derivatives.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

variable {I : Set ℝ} {L : Law} {t x K : ℝ}

/-- The combined rapidity to velocity map is nonexpanding. -/
theorem tanh_lip : LipschitzWith 1 tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z => (tanh_rate z).differentiableAt) ?_
  intro z
  rw [(tanh_rate z).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos (cosh_pos z)))]
  apply (div_le_iff₀ (sq_pos_of_pos (cosh_pos z))).mpr
  nlinarith [one_le_cosh z]

/-- The speed perturbation is bounded by the invariant perturbations. -/
theorem speed_lip (r s p q : ℝ) :
    |speed r s - speed p q| ≤ |r-p| + |s-q| := by
  have h := tanh_lip.dist_le_mul ((3*r+s)/4) ((3*p+q)/4)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  apply h.trans
  rw [abs_le]
  constructor <;> linarith [le_abs_self (r-p), le_abs_self (s-q),
    neg_le_abs (r-p), neg_le_abs (s-q)]

namespace Classical

variable (F G : Classical L I)

/-- Positive quadratic form in the invariant perturbations. -/
def energy : C1 I :=
  ((F.R.sub G.R).mul (F.R.sub G.R)).add ((F.S.sub G.S).mul (F.S.sub G.S))

/-- Characteristic flux of the relative energy. -/
def flux : C1 I :=
  ((F.R.velocity F.S).mul ((F.R.sub G.R).mul (F.R.sub G.R))).add
    ((F.S.velocity F.R).mul ((F.S.sub G.S).mul (F.S.sub G.S)))

/-- Pointwise relative energy in terms of both invariant differences. -/
theorem energy_eq (t x : ℝ) :
    (F.energy G).val t x =
      (F.R.val t x - G.R.val t x)^2 + (F.S.val t x - G.S.val t x)^2 := by
  simp only [energy, C1.add, C1.mul, C1.sub, sq]

/-- Relative energy is nonnegative. -/
theorem nonneg (t x : ℝ) : 0 ≤ (F.energy G).val t x := by
  rw [energy_eq]
  positivity

/-- No energy influx at an inward-moving lightlike boundary. -/
theorem causal (t x : ℝ) : |(F.flux G).val t x| ≤ (F.energy G).val t x := by
  rw [energy_eq]
  simp only [flux, C1.add, C1.mul, C1.sub, C1.velocity, ← sq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [abs_mul, abs_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (subluminal _ _).le

/-- A local bound on the first derivatives controlling energy growth. -/
def Gradients (K t x : ℝ) :=
  |(F.R.velocity F.S).dx t x| ≤ K ∧ |(F.S.velocity F.R).dx t x| ≤ K ∧
    |G.R.dx t x| ≤ K ∧ |G.S.dx t x| ≤ K

private theorem source {r s p q i j : ℝ} (hi : |i| ≤ K) (hj : |j| ≤ K) :
    i * ((r-p)*(r-p)) + 2 * (r-p) * (speed p q - speed r s) * j ≤
      4 * K * ((r-p)^2 + (s-q)^2) := by
  have hk := (abs_nonneg i).trans hi
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self i).trans hi) (sq_nonneg (r-p))
  have h₂ : 2 * (r-p) * (speed p q - speed r s) * j ≤
      2 * |r-p| * (|r-p| + |s-q|) * K := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_sub_comm (speed p q)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (speed_lip r s p q) (by positivity))
      hj (abs_nonneg _) (by positivity)
  have h₃ : (r-p)^2 + 2 * |r-p| * (|r-p| + |s-q|) ≤
      4 * ((r-p)^2 + (s-q)^2) := by
    nlinarith [sq_nonneg (|r-p| - |s-q|), sq_abs (r-p), sq_abs (s-q), sq_nonneg (s-q)]
  linarith [mul_le_mul_of_nonneg_right h₃ hk]

private theorem piece (R S P Q : C1 I) (t x : ℝ)
    (hR : R.dt t x + speed (R.val t x) (S.val t x) * R.dx t x = 0)
    (hP : P.dt t x + speed (P.val t x) (Q.val t x) * P.dx t x = 0)
    (hi : |(R.velocity S).dx t x| ≤ K) (hj : |P.dx t x| ≤ K) :
    let A := (R.sub P).mul (R.sub P)
    A.dt t x + ((R.velocity S).mul A).dx t x ≤
      4 * K * ((R.val t x - P.val t x)^2 + (S.val t x - Q.val t x)^2) := by
  apply le_trans _ (source (r := R.val t x) (s := S.val t x)
    (p := P.val t x) (q := Q.val t x) hi hj)
  simp only [C1.mul, C1.sub, C1.velocity]
  rw [show R.dt t x = _ from eq_neg_of_add_eq_zero_left hR,
    show P.dt t x = _ from eq_neg_of_add_eq_zero_left hP]
  exact le_of_eq (by ring)

/-- Differential relative-energy estimate without freezing either family. -/
theorem production (ht : t ∈ I) (hg : F.Gradients G K t x) :
    (F.energy G).dt t x + (F.flux G).dx t x ≤ 8*K * (F.energy G).val t x := by
  obtain ⟨hR, hS⟩ := F.system ht x
  obtain ⟨hP, hQ⟩ := G.system ht x
  have h₁ := piece _ _ _ _ t x hR hP hg.1 hg.2.2.1
  have h₂ := piece _ _ _ _ t x hS hQ hg.2.1 hg.2.2.2
  rw [energy_eq]
  simp only [energy, flux, C1.add]
  linarith

end Classical


end PhyslibElectromagnetism.Curved.Fast
