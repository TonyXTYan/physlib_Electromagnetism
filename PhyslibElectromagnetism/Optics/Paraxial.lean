/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Waves.Spectrum
public import PhyslibElectromagnetism.Optics.Maxwell3D
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Forward angular spectra and the paraxial approximation

Use exp(i K·x − i ω t) and a homogeneous, lossless medium. The axial wave
number z is nonnegative, p is the squared transverse wave number and k > 0
is the bulk wave number, all wave numbers in rad/m. L is a distance in m.
The finite spectrum is one scalar field component in a periodic sampled
representation. Only occupied bins must be propagating. No quadrature,
aliasing or evanescent-tail estimate is included.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Paraxial

/-- The quadratic approximation overestimates the axial wave number.
The exact remainder includes grazing incidence (z = 0) and vanishes
at normal incidence (p = 0). -/
theorem defect {p k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (h : p + z^2 = k^2) :
    k - p/(2*k) - z = p^2 / (2*k*(k+z)^2) := by
  rw [show p = k^2-z^2 by linarith]
  have : 0 < k + z := by positivity
  field_simp
  ring

open Complex

private theorem phase (a b : ℝ) :
    ‖exp (I * a) - exp (I * b)‖ ≤ |a-b| := by
  have e : exp (I * a) - exp (I * b) = (exp (I * (↑(a-b) : ℂ)) - 1) * exp (I * b) := by
    rw [sub_mul, one_mul, ← exp_add, ofReal_sub]
    ring_nf
  rw [e, norm_mul, norm_exp_I_mul_ofReal, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A forward propagating component accumulates at most L p²/(2 k³)
absolute complex amplitude error per unit incident amplitude. -/
theorem phase_error {p k z L : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
    (h : p + z^2 = k^2) (hl : 0 ≤ L) :
    ‖exp (I * (↑(L*(k-p/(2*k))) : ℂ)) - exp (I * (↑(L*z) : ℂ))‖ ≤ L*p^2/(2*k^3) := by
  apply (phase _ _).trans
  rw [← mul_sub, defect hk hz h, abs_of_nonneg (by positivity), ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    2*k^3 = 2*k*k^2 := by ring
    _ ≤ 2*k*(k+z)^2 := by gcongr; linarith

open ZMod Finset Spectrum

/-- In a band p ≤ P the squared sample error is at most the squared
worst phase error times the input energy. This uses the library DFT
normalisation on both sides. For example a single on-axis bin has P = 0. -/
theorem propagation_error {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (p z : ZMod N → ℝ) {P k L : ℝ} (hk : 0 < k) (hl : 0 ≤ L)
    (band : ∀ j, dft f j ≠ 0 → 0 ≤ p j ∧ p j ≤ P ∧ 0 ≤ z j ∧ p j + z j ^ 2 = k^2) :
    let exactH j := exp (I * (↑(L*z j) : ℂ))
    let approxH j := exp (I * (↑(L*(k-p j/(2*k))) : ℂ))
    ∑ i, ‖(propagate approxH f - propagate exactH f) i‖ ^ 2 ≤
      (L*P^2/(2*k^3))^2 * ∑ i, ‖f i‖ ^ 2 := by
  intro H G
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N from Nat.cast_pos.mpr (NeZero.pos N))
  rw [mul_left_comm (N : ℝ), ← parseval, ← parseval, map_sub, propagate, propagate,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply, ← sub_mul, norm_mul, mul_pow]
  by_cases h : dft f j = 0
  · simp [h]
  obtain ⟨hp, hP, hz, hd⟩ := band j h
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (phase_error hk hz hd hl).trans
  gcongr

open Space Maxwell3D
local notation "Vec" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => Space 3 → Vec

/-- First spatial derivatives of the sine quadrature of a plane wave at
one point. This is the local ansatz B = A₀ sin(K·x), A = A₀ cos(K·x)
with arbitrary origin of phase. No direction or polarisation is fixed. -/
def plane (K : Fin 3 → ℝ) (A B : Field) (x : Space 3) : Prop :=
  ∀ i j, Space.deriv j (fun y => B y i) x = K j * A x i

private theorem curl_plane {K : Fin 3 → ℝ} {x : Space 3} {A B C : Field} {a : ℝ}
    (h : plane K A B x) (hc : (∇ ⨯ B) x = a • C x) (i : Fin 3) :
    K (i+1)*A x (i+2) - K (i+2)*A x (i+1) = a*C x i := by
  rw [← h, ← h]
  exact congrArg (fun v : Vec => v i) hc

/-- Derive the dispersion relation used in the spectral error bound
from the two 3D curl laws and electric Gauss law. Choose a point and
phase at which the real electric quadrature is nonzero. -/
theorem dispersion {ε μ ω : ℝ} {A B C D : Field} {K : Fin 3 → ℝ} {x : Space 3}
    (hw : ω ≠ 0) (h : laws ε μ (instant ω A B) (instant ω C D) x)
    (he : plane K A B x) (hm : plane K C D x) (ha : A x ≠ 0) :
    K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 = ε*μ*ω^2 := by
  have q : instant ω A B (Real.pi / 2 / ω) = B := by
    ext
    simp [instant, mul_div_cancel₀ _ hw]
  have hg := (h (Real.pi / 2 / ω)).1
  rw [q, Space.div, Fin.sum_univ_three, he, he, he] at hg
  obtain ⟨_, hb, _, hd⟩ := quadrature_curls hw h
  have e₀ : K 1*A x 2 - K 2*A x 1 = μ*ω*C x 0 := curl_plane he hb 0
  have e₁ : K 2*A x 0 - K 0*A x 2 = μ*ω*C x 1 := curl_plane he hb 1
  have e₂ : K 0*A x 1 - K 1*A x 0 = μ*ω*C x 2 := curl_plane he hb 2
  have m₀ : K 1*C x 2 - K 2*C x 1 = -(ε*ω)*A x 0 := curl_plane hm hd 0
  have m₁ : K 2*C x 0 - K 0*C x 2 = -(ε*ω)*A x 1 := curl_plane hm hd 1
  have m₂ : K 0*C x 1 - K 1*C x 0 = -(ε*ω)*A x 2 := curl_plane hm hd 2
  suffices (K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 - ε*μ*ω^2) • A x = 0 from
    sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ha)
  ext i
  change _ * A x i = (0 : ℝ)
  fin_cases i
  · change _ * A x 0 = (0 : ℝ)
    linear_combination K 0 * hg - K 1 * e₂ + K 2 * e₁ - μ*ω * m₀
  · change _ * A x 1 = (0 : ℝ)
    linear_combination K 1 * hg - K 2 * e₀ + K 0 * e₂ - μ*ω * m₁
  · change _ * A x 2 = (0 : ℝ)
    linear_combination K 2 * hg - K 0 * e₁ + K 1 * e₀ - μ*ω * m₂

/-- End-to-end estimate for a finite angular spectrum. At each occupied
bin assume a nonzero local plane-wave solution of the full Maxwell laws
with the specified wave vector and common frequency. P bounds the
squared transverse wave number. Each polarisation component uses the
same propagation phase. -/
theorem maxwell_error {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (K : ZMod N → Fin 3 → ℝ)
    {ε μ ω P k L : ℝ} (hw : ω ≠ 0) (hk : 0 < k) (hbulk : k^2 = ε*μ*ω^2) (hl : 0 ≤ L)
    (band : ∀ j, dft f j ≠ 0 → K j 0 ^ 2 + K j 1 ^ 2 ≤ P ∧ 0 ≤ K j 2 ∧
      ∃ (A B C D : Field) (x : Space 3), laws ε μ (instant ω A B) (instant ω C D) x ∧
        plane (K j) A B x ∧ plane (K j) C D x ∧ A x ≠ 0) :
    let p j := K j 0 ^ 2 + K j 1 ^ 2
    let exactH j := exp (I * (↑(L*K j 2) : ℂ))
    let approxH j := exp (I * (↑(L*(k-p j/(2*k))) : ℂ))
    ∑ i, ‖(propagate approxH f - propagate exactH f) i‖ ^ 2 ≤
      (L*P^2/(2*k^3))^2 * ∑ i, ‖f i‖ ^ 2 := by
  intro p
  apply propagation_error f p (fun j => K j 2) hk hl
  intro j hj
  obtain ⟨hp,hz,_,_,_,_,_,h,he,hm,ha⟩ := band j hj
  exact ⟨by dsimp [p]; positivity, hp, hz, (dispersion hw h he hm ha).trans hbulk.symm⟩

end PhyslibElectromagnetism.Paraxial
