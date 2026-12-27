/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Electromagnetic invariants under an arbitrary inertial boost

Use right-handed Cartesian components in coincident inertial axes at one
event. Write E for electric field and F for cB, both in V/m. The primed
observer moves at +cβ in the unprimed frame. The passive transformation of
the electric field is the input law. By duality the same expression with
(F, −E) gives F′. The algebraic invariants hold for every subluminal β,
including zero. They make no assumptions on field derivatives or sources.
-/

@[expose] public section

noncomputable section
namespace PhyslibElectromagnetism.Relativity
open Matrix
local notation "Vec" => Fin 3 → ℝ

/-- Lorentz factor for |β| < 1. -/
def gamma (β : Vec) : ℝ := 1 / Real.sqrt (1 - β ⬝ᵥ β)

/-- Electric field in the moving frame, with F = cB and |β| < 1. -/
def boost (β E F : Vec) : Vec :=
  gamma β • (E + β ⨯₃ F) - (gamma β ^ 2 / (gamma β + 1) * (β ⬝ᵥ E)) • β

variable {β : Vec}

private theorem gamma_sq (h : β ⬝ᵥ β < 1) : gamma β ^ 2 * (1 - β ⬝ᵥ β) = 1 := by
  have hp := sub_pos.mpr h
  unfold gamma
  rw [div_pow, Real.sq_sqrt hp.le, one_pow, div_mul_cancel₀ _ hp.ne']

private theorem correction (h : β ⬝ᵥ β < 1) :
    let r := gamma β ^ 2 / (gamma β + 1)
    r ^ 2 * (β ⬝ᵥ β) - 2 * gamma β * r = -(gamma β ^ 2) := by
  have hg : 0 < gamma β := one_div_pos.mpr (Real.sqrt_pos_of_pos (sub_pos.mpr h))
  have hne := (add_pos hg zero_lt_one).ne'
  dsimp only
  field_simp
  linear_combination -gamma_sq h

private theorem boost_dot (h : β ⬝ᵥ β < 1) (E F G H : Vec) :
    boost β E F ⬝ᵥ boost β G H =
      gamma β ^ 2 * (E ⬝ᵥ G + E ⬝ᵥ (β ⨯₃ H) + G ⬝ᵥ (β ⨯₃ F) +
        (β ⬝ᵥ β) * (F ⬝ᵥ H) - (β ⬝ᵥ H) * (β ⬝ᵥ F) - (β ⬝ᵥ E) * (β ⬝ᵥ G)) := by
  simp only [boost, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    add_dotProduct, dotProduct_add, smul_eq_mul, cross_dot_cross, dot_self_cross,
    dotProduct_comm (β ⨯₃ F) β, dotProduct_comm (β ⨯₃ F) G, dotProduct_comm E β,
    dotProduct_comm F β]
  linear_combination (β ⬝ᵥ E) * (β ⬝ᵥ G) * correction h

/-- The mixed invariant E·F is unchanged. Dividing by c gives E·B. -/
theorem mixed_invariant (h : β ⬝ᵥ β < 1) (E F : Vec) :
    boost β E F ⬝ᵥ boost β F (-E) = E ⬝ᵥ F := by
  rw [boost_dot h]
  simp only [map_neg, dotProduct_neg, dot_cross_self, dotProduct_comm F E]
  linear_combination (E ⬝ᵥ F) * gamma_sq h

/-- The signed difference of squared magnitudes E² − c²B² is unchanged. -/
theorem square_invariant (h : β ⬝ᵥ β < 1) (E F : Vec) :
    boost β E F ⬝ᵥ boost β E F - boost β F (-E) ⬝ᵥ boost β F (-E) =
      E ⬝ᵥ E - F ⬝ᵥ F := by
  have triple : F ⬝ᵥ (β ⨯₃ E) = -(E ⬝ᵥ (β ⨯₃ F)) := by
    rw [triple_product_permutation, ← cross_anticomm F E, dotProduct_neg,
      ← triple_product_permutation]
  rw [boost_dot h, boost_dot h]
  simp only [map_neg, dotProduct_neg, neg_dotProduct, triple]
  linear_combination (E ⬝ᵥ E - F ⬝ᵥ F) * gamma_sq h

/-- For a uniformly moving point charge let r > 0 be the simultaneous
separation in metres, m the velocity β projected on the separation direction,
and q = 1−|β|² > 0. The past-light-cone equation has exactly one positive
light-travel length L = c(t−tᵣ). Its value is given here in metres. -/
theorem retarded_length (r m q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    let L := r * (Real.sqrt (m^2+q) + m) / q
    0 < L ∧ ∀ s : ℝ, 0 < s → (q*s^2 - 2*r*m*s - r^2 = 0 ↔ s = L) := by
  intro L
  set w := Real.sqrt (m^2+q)
  have hw : w^2 = m^2+q := Real.sq_sqrt (add_nonneg (sq_nonneg m) hq.le)
  have hp : 0 < w+m := by nlinarith [Real.sqrt_nonneg (m^2+q)]
  have hm : 0 < w-m := by nlinarith [Real.sqrt_nonneg (m^2+q)]
  have ha : 0 < L := div_pos (mul_pos hr hp) hq
  refine ⟨ha, fun s hs => ?_⟩
  have factor : q*s^2 - 2*r*m*s - r^2 = (s-L)*(q*s+r*(w-m)) := by
    unfold L
    field_simp
    linear_combination (r^2) * hw
  rw [factor, mul_eq_zero, sub_eq_zero, or_iff_left (add_pos (mul_pos hq hs) (mul_pos hr hm)).ne']

end PhyslibElectromagnetism.Relativity

end
