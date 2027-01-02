/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Associated

/-!
# Polynomial factors of the associated Legendre modes

Extend the two slope identities of QMKitChecks.Quadrature.leg_slopes
to all orders using the simultaneous recurrence in Angular. With
x = cos θ, the factor remaining in Pₗᵏ after dividing out (−sin θ)ᵏ
is the kth derivative of the ordinary Legendre polynomial. These
derivatives extend across both endpoints.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

/-- The kth polynomial derivative of Pₗ. -/
def D (l : ℕ) : ℕ → ℝ → ℝ
  | 0 => legendre l
  | k+1 => deriv (D l k)

variable (l k : ℕ)

/-- Smoothness on the full real line, at every finite order. -/
theorem D_smooth (n : ℕ) : ContDiff ℝ n (D l k) := by
  induction k generalizing n with
  | zero => exact (smooth l n).1
  | succ k ih =>
    rw [D]
    apply ContDiff.deriv'
    simpa using ih (n+1)

/-- Each polynomial has the next one as its derivative. -/
theorem D_deriv (x : ℝ) : HasDerivAt (D l k) (D l (k+1) x) x :=
  ((D_smooth l k 1).differentiable (by simp) x).hasDerivAt

/-- The slope identities for arbitrary angular order. -/
theorem D_slopes (x : ℝ) :
    D (l+1) (k+1) x = ((l : ℝ)+1+k)*D l k x + x*D l (k+1) x ∧
    x*D (l+1) (k+1) x - D l (k+1) x = ((l : ℝ)+1-k)*D (l+1) k x := by
  induction k generalizing x with
  | zero =>
    have H : legendre (l+1) = fun y => y * legendre l y - axial l y / ((l : ℝ) + 1) := rfl
    have e : D (l+1) 1 x = ((l : ℝ)+1)*D l 0 x + x*D l 1 x := by
      change deriv (legendre (l+1)) x = _
      have hp := ((smooth l 1).1.differentiable (by simp) x).hasDerivAt
      rw [H, (((hasDerivAt_id' x).fun_mul hp).fun_sub
        ((system l x).2.div_const ((l : ℝ)+1))).deriv]
      simp only [D,eigen]
      field_simp
      ring
    simp only [Nat.cast_zero, add_zero, sub_zero, e, true_and]
    change x*(((l : ℝ)+1)*legendre l x+x*deriv (legendre l) x) -
      deriv (legendre l) x = ((l : ℝ)+1) * legendre (l+1) x
    simp only [H, ← (system l x).1]
    field_simp
    ring
  | succ k ih =>
    have h₁ := D_deriv (l+1) (k+1) x
    have h₂ := (((D_deriv l k x).const_mul ((l : ℝ)+1+k)).fun_add
      ((hasDerivAt_id' x).fun_mul (D_deriv l (k+1) x)))
    have h₃ := ((hasDerivAt_id' x).fun_mul h₁).fun_sub (D_deriv l (k+1) x)
    have h₄ := (D_deriv (l+1) k x).const_mul ((l : ℝ)+1-k)
    have a := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => (ih y).1))
    have b := h₃.unique (h₄.congr_of_eventuallyEq (Eventually.of_forall fun y => (ih y).2))
    push_cast
    constructor
    · linear_combination a
    · linear_combination b

/-- At the least degree for a fixed order the polynomial factor
is a strictly positive constant. -/
theorem diagonal (k : ℕ) : ∃ c : ℝ, 0 < c ∧ D k k = fun _ => c := by
  induction k with
  | zero => exact ⟨1,one_pos,rfl⟩
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨((k : ℝ)+1+k)*c,by positivity,funext fun x => ?_⟩
    rw [(D_slopes k k x).1, (show D k (k+1) = deriv (D k k) from rfl), e]
    simp

/-- Raising degree by one at fixed order. -/
theorem D_up (x : ℝ) :
    ((l : ℝ)+1-k)*D (l+1) k x =
      ((l : ℝ)+1+k)*x*D l k x - (1-x^2)*D l (k+1) x := by
  obtain ⟨a,b⟩ := D_slopes l k x
  linear_combination x*a-b

/-- Multiplication by the polar coordinate in the interior of the
degree recurrence. -/
theorem D_bonnet (x : ℝ) :
    (2*(l : ℝ)+3)*x*D (l+1) k x =
      ((l : ℝ)+2-k)*D (l+2) k x + ((l : ℝ)+1+k)*D l k x := by
  obtain ⟨a,b⟩ := D_slopes l k x
  have c := D_up (l+1) k x
  push_cast at c
  linear_combination a - x*b - c

private theorem sin_power {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (fun t => (-sin t)^k) (k*cos θ / sin θ * (-sin θ)^k) θ := by
  apply (((hasDerivAt_sin θ).fun_neg).fun_pow k).congr_deriv
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp

/-- Bridge to the associated Legendre factor of the actual Maxwell
potential on its regular angular chart. -/
theorem P_eq_D {θ : ℝ} (hs : sin θ ≠ 0) : P l k θ = (-sin θ)^k * D l k (cos θ) := by
  induction k generalizing θ with
  | zero => simp [P,associated,D]
  | succ k ih =>
    have d := (sin_power k hs).fun_mul ((D_deriv l k (cos θ)).comp θ (hasDerivAt_cos θ))
    have e := (assoc_system l k hs).1.unique (d.congr_of_eventuallyEq (by
      filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with t ht
      exact ih ht))
    simp only [Function.comp_apply] at e
    rw [raise_p, ih hs, (div_eq_iff hs).mp e, pow_succ]
    field_simp
    ring

end PhyslibElectromagnetism.Curved.Angular
