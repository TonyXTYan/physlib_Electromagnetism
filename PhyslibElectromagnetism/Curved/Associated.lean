/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Angular

/-!
# Associated Legendre functions and real azimuthal harmonics

The recurrence in Angular supplies the axisymmetric scalar and its
weighted derivative. Raise the azimuthal order by one at a time and
verify the two derivative identities for every order. This gives both
real angular phases, without choosing a complex square root or a
normalisation of the spherical harmonics. Work on 0 < θ < π, or
more generally away from sin θ = 0. Angles are in radians.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Filter Topology Set

/-- Order raising on pairs of functions (P, sin θ ∂θP). -/
def step (l k : ℕ) (v : (ℝ → ℝ) × (ℝ → ℝ)) :=
  let P (θ : ℝ) := (v.2 θ - k * cos θ * v.1 θ) / sin θ
  (P, fun θ => -((k : ℝ)+1)*cos θ*P θ + (eigen k - eigen l)*sin θ*v.1 θ)

/-- Associated Legendre function and its weighted polar derivative,
with the Condon–Shortley phase. -/
def associated (l : ℕ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun θ => legendre l (cos θ), fun θ => -profile l θ)
  | k+1 => step l k (associated l k)

/-- Pₗᵏ(cos θ), scalar part of the real spherical harmonic. -/
def P (l k : ℕ) := (associated l k).1

/-- sin θ ∂θ Pₗᵏ(cos θ), regular on the polar chart. -/
def Q (l k : ℕ) := (associated l k).2

variable (l k : ℕ) {θ : ℝ}

/-- The raising operator on the first component. -/
theorem raise_p (θ : ℝ) :
    P l (k+1) θ = (Q l k θ - k * cos θ * P l k θ) / sin θ := rfl

/-- Its companion identity on the weighted derivative. -/
theorem raise_q (θ : ℝ) :
    Q l (k+1) θ = -((k : ℝ)+1)*cos θ*P l (k+1) θ +
      (eigen k - eigen l)*sin θ*P l k θ := rfl

/-- Every order is smooth away from the polar axes. -/
theorem assoc_smooth (n : ℕ) (hs : sin θ ≠ 0) :
    ContDiffAt ℝ n (P l k) θ ∧ ContDiffAt ℝ n (Q l k) θ := by
  induction k with
  | zero =>
    exact ⟨((smooth l n).1.comp contDiff_cos).contDiffAt,
      ((smooth l n).2.comp contDiff_cos).neg.contDiffAt⟩
  | succ k h =>
    have p : ContDiffAt ℝ n (P l (k+1)) θ :=
      (h.2.sub ((contDiffAt_const.mul contDiff_cos.contDiffAt).mul h.1)).div
        contDiff_sin.contDiffAt hs
    exact ⟨p, ((contDiffAt_const.mul contDiff_cos.contDiffAt).mul p).add
      ((contDiffAt_const.mul contDiff_sin.contDiffAt).mul h.1)⟩

/-- Associated Legendre's equation written as a pair of first derivatives.
The azimuthal term k²/sin θ will cancel against the φ derivative. -/
theorem assoc_system (hs : sin θ ≠ 0) :
    HasDerivAt (P l k) (Q l k θ / sin θ) θ ∧
    HasDerivAt (Q l k) (((k : ℝ)^2 / sin θ - eigen l * sin θ) * P l k θ) θ := by
  induction k with
  | zero =>
    constructor
    · have a := ((smooth l 1).1.differentiable (by decide) (cos θ)).hasDerivAt
      apply (a.comp θ (hasDerivAt_cos θ)).congr_deriv
      change _ = -profile l θ / sin θ
      rw [profile_eq, factor]
      field_simp
    · apply (profile_deriv l θ).fun_neg.congr_deriv
      change _ = ((_ : ℝ)^2 / sin θ - eigen l * sin θ) * legendre l (cos θ)
      simp [polarFlux]
      ring
  | succ k h =>
    have dp : HasDerivAt (P l (k+1)) (Q l (k+1) θ / sin θ) θ := by
      apply ((h.2.sub (((hasDerivAt_cos θ).const_mul (k : ℝ)).mul h.1)).div
        (hasDerivAt_sin θ) hs).congr_deriv
      rw [raise_q, raise_p]
      simp only [eigen, Pi.sub_apply, Pi.mul_apply]
      field_simp
      linear_combination -((k : ℝ)^2*P l k θ) * sin_sq_add_cos_sq θ
    refine ⟨dp, ?_⟩
    apply (((((hasDerivAt_cos θ).const_mul (-((k : ℝ)+1))).mul dp)).add
      (((hasDerivAt_sin θ).const_mul (eigen k - eigen l)).mul h.1)).congr_deriv
    rw [raise_q]
    rw [show Q l k θ = sin θ * P l (k+1) θ + k*cos θ*P l k θ by
      rw [raise_p]; field_simp; ring]
    rw [eigen]
    push_cast
    field_simp
    linear_combination (((k : ℝ)+1)^2*P l (k+1) θ) * sin_sq_add_cos_sq θ

/-- Every allowed azimuthal order is genuinely nonzero on the regular
chart, even though particular latitudes may be nodes. -/
theorem assoc_nonzero (hk : k ≤ l) :
    ∃ θ ∈ Ioo (0 : ℝ) π, P l k θ ≠ 0 := by
  induction k with
  | zero =>
    have h : ContinuousAt (P l 0) 0 := ((smooth l 1).1.continuous.comp continuous_cos).continuousAt
    have hn : P l 0 0 ≠ 0 := by
      change legendre l (cos 0) ≠ 0
      rw [cos_zero, (endpoint l).1]
      norm_num
    have hp : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < π :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)
    obtain ⟨t, ⟨ha, hb⟩, hd⟩ := ((hp.and self_mem_nhdsWithin).and
      ((h.eventually_ne hn).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, ⟨hb, ha⟩, hd⟩
  | succ k ih =>
    obtain ⟨t, ht, hn⟩ := ih (Nat.le_of_succ_le hk)
    have hs := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    by_contra! he
    have hz : P l (k+1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact he u hu
    have e := (assoc_system l (k+1) hs).1.unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)
    rw [raise_q, he t ht, mul_zero, zero_add] at e
    have hkl : (k : ℝ) < l := by exact_mod_cast hk
    have hd : eigen k < eigen l := by
      unfold eigen
      nlinarith
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd.ne) hs) hn) hs) e

/-- Azimuthal sinusoid of order k and arbitrary phase. -/
def phase (k : ℕ) (δ φ : ℝ) := cos (k*φ+δ)

/-- First azimuthal derivative. -/
def slope (k : ℕ) (δ φ : ℝ) := -(k : ℝ)*sin (k*φ+δ)

/-- The azimuthal phase obeys the real harmonic equation with eigenvalue k². -/
theorem phase_system (δ φ : ℝ) :
    HasDerivAt (phase k δ) (slope k δ φ) φ ∧
    HasDerivAt (slope k δ) (-((k : ℝ)^2)*phase k δ φ) φ := by
  have d : HasDerivAt (fun z : ℝ => k*z+δ) k φ := by
    simpa using (((hasDerivAt_id' φ).const_mul (k : ℝ)).add_const δ)
  constructor
  · apply d.cos.congr_deriv
    unfold slope
    ring
  · apply (d.sin.const_mul (-(k : ℝ))).congr_deriv
    unfold phase
    ring

/-- Both angular phases are smooth. -/
theorem phase_smooth (δ : ℝ) (n : ℕ) :
    ContDiff ℝ n (phase k δ) ∧ ContDiff ℝ n (slope k δ) := by
  have h : ContDiff ℝ n (fun φ : ℝ => k*φ+δ) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact ⟨contDiff_cos.comp h, contDiff_const.mul (contDiff_sin.comp h)⟩

end PhyslibElectromagnetism.Curved.Angular
