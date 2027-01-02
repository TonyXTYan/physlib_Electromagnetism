/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.LegendreSlopes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular modes of a chordal pole

Use s = √(2−2 cos θ) on a unit sphere. After the azimuthal integral,
the measure is s ds. The singularity 1/s is integrable and contributes
exactly one to each Legendre mode, including the monopole. The identities
below use the same Legendre polynomials as the Maxwell angular modes.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Chord
open Angular Set MeasureTheory

/-- Cosine of the polar angle in chordal coordinates. -/
def z (s : ℝ) := 1-s^2/2

/-- Legendre polynomial in chordal coordinates. -/
def P (l : ℕ) (s : ℝ) := legendre l (z s)

/-- A mode contribution at the pole. The function ρ includes the
Jacobian s and so may extend continuously even for a singular field. -/
def mode (ρ : ℝ → ℝ) (l : ℕ) :=
  (2*(l:ℝ)+1)/2 * ∫ s in (0 : ℝ)..2, P l s * ρ s

/-- Continuous polynomial representative at every degree. -/
theorem continuous_P (l : ℕ) : Continuous (P l) :=
  (smooth l 0).1.continuous.comp (continuous_const.sub ((continuous_id.pow 2).div_const 2))

/-- Chordal differentiation including both endpoints. -/
theorem dP (l : ℕ) (s : ℝ) :
    HasDerivAt (P l) (-s * D l 1 (z s)) s := by
  have h : HasDerivAt z (-s) s := by
    apply ((((hasDerivAt_id' s).fun_pow 2).div_const 2).const_sub 1).congr_deriv
    norm_num
  exact (D_deriv l 0 (z s)).scomp s h

/-- Boundary terms for a neighbouring Legendre pair. -/
theorem ends (l : ℕ) : P l 0 = 1 ∧ P l 2 + P (l+1) 2 = 0 := by
  constructor
  · simpa [P,z] using (endpoint l).1
  · have hu := (system l (-1)).1.symm
    have hp : legendre (l+1) (-1) =
        -1 * legendre l (-1) - axial l (-1) / ((l:ℝ)+1) := rfl
    norm_num [P,z,hp,hu]

private theorem slopes (l : ℕ) (x : ℝ) :
    D (l+1) 1 x = ((l:ℝ)+1) * legendre l x + x * D l 1 x ∧
      x * D (l+1) 1 x - D l 1 x = ((l:ℝ)+1) * legendre (l+1) x := by
  have h := D_slopes l 0 x
  simp only [Nat.cast_zero, add_zero, sub_zero] at h
  exact h

private theorem pair_deriv (l : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * (P l t + P (l+1) t))
      ((2*(l:ℝ)+3)*P (l+1) s - (2*l+1)*P l s) s := by
  apply ((hasDerivAt_id' s).fun_mul ((dP l s).fun_add (dP (l+1) s))).congr_deriv
  obtain ⟨h₁,h₂⟩ := slopes l (z s)
  unfold P
  unfold z at *
  linear_combination 2*h₂ - 2*h₁

/-- Every individual regularisation counterterm is the same. -/
theorem singular (l : ℕ) : mode (fun _ => 1) l = 1 := by
  induction l with
  | zero =>
    change (2*((0:ℕ):ℝ)+1)/2 * (∫ _ in (0 : ℝ)..2, (1:ℝ)*1) = 1
    norm_num
  | succ l ih =>
    have h₁ : IntervalIntegrable (fun s => (2*(l:ℝ)+3)*P (l+1) s) volume 0 2 :=
      (continuous_const.mul (continuous_P _)).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun s => (2*(l:ℝ)+1)*P l s) volume 0 2 :=
      (continuous_const.mul (continuous_P _)).intervalIntegrable _ _
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => pair_deriv l s)
      (h₁.sub h₂)
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, (ends l).2] at he
    simp only [mode, mul_one] at ih ⊢
    push_cast
    linarith

/-- The partial angular sum is a single endpoint derivative. -/
theorem dirichlet_deriv (l : ℕ) (s : ℝ) :
    HasDerivAt (fun t => P l t + P (l+1) t)
      (-s * ∑ k ∈ Finset.range (l+1), (2*(k:ℝ)+1)*P k s) s := by
  have he (n : ℕ) : D n 1 (z s) + D (n+1) 1 (z s) =
      ∑ k ∈ Finset.range (n+1), (2*(k:ℝ)+1)*P k s := by
    induction n with
    | zero =>
      have hh : D 0 1 (z s) = 0 := deriv_const _ _
      rw [(slopes 0 (z s)).1, hh]
      simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n+1), ← ih]
      unfold P
      have h := (slopes (n+1) (z s)).1
      push_cast at h ⊢
      linear_combination h + (slopes n (z s)).2
  apply ((dP l s).fun_add (dP (l+1) s)).congr_deriv
  rw [← he]
  ring

/-- The difference of neighbouring modes controls the pair integral
away from zero chordal distance. -/
theorem difference_deriv (l : ℕ) (s : ℝ) :
    HasDerivAt (fun t => P (l+1) t - P l t)
      (-s * (D (l+1) 1 (z s) - D l 1 (z s))) s ∧
    (1+z s) * (D (l+1) 1 (z s) - D l 1 (z s)) =
      ((l:ℝ)+1) * (P l s + P (l+1) s) := by
  constructor
  · apply ((dP (l+1) s).fun_sub (dP l s)).congr_deriv
    ring
  · obtain ⟨h₁,h₂⟩ := slopes l (z s)
    unfold P
    linear_combination h₁+h₂


private theorem energy (l : ℕ) (x : ℝ) :
    (1-x^2) * legendre l x ^ 2 + (axial l x / ((l:ℝ)+1))^2 ≤ 1-x^2 := by
  induction l with
  | zero => simp [legendre, axial, pair]
  | succ l ih =>
    have hn : 0 < (l:ℝ)+1 := by positivity
    have he : (1-x^2) * legendre (l+1) x ^ 2 + (axial (l+1) x / ((l:ℝ)+1))^2 =
        (1-x^2) * legendre l x ^ 2 + (axial l x / ((l:ℝ)+1))^2 := by
      change (1-x^2)*(x*legendre l x-axial l x/((l:ℝ)+1))^2 +
        ((((l:ℝ)+1)*(1-x^2)*legendre l x+x*axial l x)/((l:ℝ)+1))^2 = _
      field_simp
      ring
    apply le_trans _ (he.le.trans ih)
    apply add_le_add le_rfl
    rw [div_pow, div_pow]
    push_cast
    gcongr
    linarith

/-- Uniform bound in the closed angular interval for all degrees. -/
theorem bound (l : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) : ‖P l s‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le hs.1 with h|h
  · rw [← h, (ends l).1, abs_one]
  rcases eq_or_lt_of_le hs.2 with e|e
  · subst s
    induction l with
    | zero => simp [P,legendre,pair]
    | succ l ih =>
      rw [show P (l+1) 2 = -P l 2 by linarith [(ends l).2], abs_neg]
      exact ih
  have hz : 0 < 1 - (z s)^2 := by
    have ha : -1 < z s := by unfold z; nlinarith
    have hb : z s < 1 := by unfold z; nlinarith
    nlinarith
  have hl : (P l s)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hz
    rw [mul_one]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy l (z s))
  nlinarith [sq_abs (P l s)]

end PhyslibElectromagnetism.Curved.Chord
