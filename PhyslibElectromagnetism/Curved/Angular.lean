/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Axisymmetric magnetic multipoles

For x = cos θ the axial covector harmonic is Uₗ(x) dφ with
Uₗ(x) = (1−x²) P'ₗ(x). The ordinary (unshifted) Legendre polynomial Pₗ
is normalised by Pₗ(1) = 1. We construct both polynomials together by a
first-order recurrence. This gives the weighted derivative identities
needed for Maxwell's equations without any division at a pole. The
angle θ is in radians. For example, ℓ = 1 gives sin²θ.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular

/-- Angular eigenvalue ℓ(ℓ+1). -/
def eigen (l : ℕ) : ℝ := l * ((l : ℝ) + 1)

/-- Simultaneous polynomial recurrence for (Pₗ,Uₗ). -/
def pair : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 1, fun _ => 0)
  | l+1 =>
    let z := pair l
    (fun x => x * z.1 x - z.2 x / ((l : ℝ) + 1),
     fun x => ((l : ℝ) + 1) * (1-x^2) * z.1 x + x * z.2 x)

/-- Legendre polynomial Pₗ evaluated at x. -/
def legendre (l : ℕ) := (pair l).1

/-- Axial polynomial Uₗ. -/
def axial (l : ℕ) := (pair l).2

private theorem rec_p (l : ℕ) : legendre (l+1) =
    fun x => x * legendre l x - axial l x / ((l : ℝ) + 1) := rfl

private theorem rec_u (l : ℕ) : axial (l+1) =
    fun x => ((l : ℝ) + 1) * (1-x^2) * legendre l x + x * axial l x := rfl

/-- Both polynomial components are smooth to every finite order. -/
theorem smooth (l n : ℕ) : ContDiff ℝ n (legendre l) ∧ ContDiff ℝ n (axial l) := by
  induction l with
  | zero => exact ⟨contDiff_const, contDiff_const⟩
  | succ l ih =>
    rw [rec_p, rec_u]
    exact ⟨(contDiff_id.mul ih.1).sub (ih.2.div_const _),
      ((contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).mul ih.1).add
        (contDiff_id.mul ih.2)⟩

/-- Legendre's equation in first-order form, including both endpoints. -/
theorem system (l : ℕ) (x : ℝ) :
    (1-x^2) * deriv (legendre l) x = axial l x ∧
    HasDerivAt (axial l) (-eigen l * legendre l x) x := by
  induction l with
  | zero =>
    change (1-x^2) * deriv (fun _ : ℝ => (1 : ℝ)) x = 0 ∧ HasDerivAt (fun _ => (0 : ℝ)) _ x
    simp [eigen, hasDerivAt_const]
  | succ l ih =>
    have dp := ((smooth l 1).1.differentiable (by simp) x).hasDerivAt
    have dx := hasDerivAt_id' x
    have hn : (l : ℝ) + 1 ≠ 0 := by positivity
    have p' : deriv (legendre (l+1)) x =
        ((l : ℝ)+1) * legendre l x + x * deriv (legendre l) x := by
      rw [rec_p, ((dx.fun_mul dp).fun_sub (ih.2.div_const ((l : ℝ)+1))).deriv]
      unfold eigen
      field_simp
      ring
    constructor
    · rw [p', rec_u]
      linear_combination x * ih.1
    · rw [rec_u, rec_p]
      have du := (((((dx.fun_pow 2).const_sub 1).const_mul ((l : ℝ)+1))).mul dp).add
        (dx.mul ih.2)
      apply du.congr_deriv
      unfold eigen
      push_cast
      field_simp
      linear_combination ((l : ℝ)+1) * ih.1

/-- Normalisation and exact slope at the north pole. -/
theorem endpoint (l : ℕ) :
    legendre l 1 = 1 ∧ axial l 1 = 0 ∧ 2 * deriv (legendre l) 1 = eigen l := by
  induction l with
  | zero => simp [legendre, axial, pair, eigen]
  | succ l ih =>
    have dp := ((smooth l 1).1.differentiable (by simp) 1).hasDerivAt
    have d := (((hasDerivAt_id' (1 : ℝ)).fun_mul dp).fun_sub
      ((system l 1).2.div_const ((l : ℝ)+1))).deriv
    simp only [rec_p, rec_u, d, ih.1, ih.2.1, zero_div, one_mul, sub_zero,
      one_pow, sub_self, mul_zero, zero_mul, add_zero, true_and]
    have t := ih.2.2
    unfold eigen at *
    push_cast
    field_simp
    linear_combination t

/-- Coefficient of dφ in the angular part of the potential. -/
def profile (l : ℕ) (θ : ℝ) := axial l (Real.cos θ)

/-- Angular factor remaining in the time and radial Maxwell fluxes. -/
def factor (l : ℕ) (θ : ℝ) := Real.sin θ * deriv (legendre l) (Real.cos θ)

/-- Regular expression for the polar derivative divided by sin θ. -/
def polarFlux (l : ℕ) (θ : ℝ) := eigen l * legendre l (Real.cos θ)

/-- The angular coefficient is smooth in θ. -/
theorem profile_smooth (l : ℕ) : ContDiff ℝ 2 (profile l) :=
  (smooth l 2).2.comp Real.contDiff_cos

/-- There is no singular quotient in the angular coefficient. -/
theorem profile_eq (l : ℕ) (θ : ℝ) : profile l θ = Real.sin θ * factor l θ := by
  rw [profile, factor, ← (system l (Real.cos θ)).1, ← Real.sin_sq, sq, mul_assoc]

/-- The axial vector harmonic of degree one is the dipole. -/
theorem dipole (θ : ℝ) : profile 1 θ = Real.sin θ ^ 2 := by
  simp [profile, axial, pair, Real.sin_sq]

/-- The polar part of dA. -/
theorem profile_deriv (l : ℕ) (θ : ℝ) :
    HasDerivAt (profile l) (polarFlux l θ * Real.sin θ) θ := by
  apply ((system l (Real.cos θ)).2.comp θ (Real.hasDerivAt_cos θ)).congr_deriv
  unfold polarFlux
  ring

/-- Differentiating the polar flux produces the angular barrier. -/
theorem polarFlux_deriv (l : ℕ) (θ : ℝ) :
    HasDerivAt (polarFlux l) (-eigen l * factor l θ) θ := by
  have h := ((smooth l 1).1.differentiable (by simp) (Real.cos θ)).hasDerivAt
  apply ((h.comp θ (Real.hasDerivAt_cos θ)).const_mul (eigen l)).congr_deriv
  unfold factor
  ring

/-- The remaining flux factor is differentiable at every latitude. -/
theorem factor_diff (l : ℕ) : Differentiable ℝ (factor l) :=
  Real.differentiable_sin.mul ((smooth l 2).1.differentiable_deriv_two.comp Real.differentiable_cos)

open Filter Topology

/-- Every positive degree has a non-node in the regular polar chart. -/
theorem nonzero {l : ℕ} (hl : 0 < l) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ 0 < factor l θ := by
  have h : 0 < deriv (legendre l) 1 := by
    have he : 0 < eigen l := by unfold eigen; positivity
    linarith only [(endpoint l).2.2, he]
  have a : ContinuousAt (fun θ => deriv (legendre l) (Real.cos θ)) 0 :=
    ((smooth l 2).1.differentiable_deriv_two.continuous.comp Real.continuous_cos).continuousAt
  have t : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < deriv (legendre l) (Real.cos θ) :=
    (a.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  have p : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < Real.pi :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)
  obtain ⟨θ, ⟨hd, ht⟩, hp⟩ := ((t.and p).and self_mem_nhdsWithin).exists
  exact ⟨θ, hp, ht, mul_pos (Real.sin_pos_of_pos_of_lt_pi hp ht) hd⟩

end PhyslibElectromagnetism.Curved.Angular
