/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Etalon
public import PhyslibElectromagnetism.Optics.MaxwellSlab
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A Gaussian solution of the paraxial wave equation

Use the carrier exp(i k z − i ω t). The envelope has unit amplitude at the
waist centre, Rayleigh range b > 0 in m and wave number k > 0 in rad/m.
The transverse coordinates x, y and axial displacement z are in metres.
The reciprocal beam parameter used by QMKit and Etalon has negative
imaginary part, so the forward field uses its complex conjugate.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Paraxial

open Complex
open scoped ComplexConjugate

/-- Complex width, with real part b and imaginary part z, in metres. -/
def width (b z : ℝ) : ℂ := b + I * z

private theorem width_ne {b : ℝ} (hb : 0 < b) (z : ℝ) : width b z ≠ 0 := by
  intro h
  have e := congrArg re h
  simp [width] at e
  exact hb.ne' e

/-- Fundamental circular Gaussian envelope with a flat phase at z = 0. -/
def gaussian (b k x y z : ℝ) : ℂ :=
  b / width b z * exp (-↑k * (↑x ^ 2 + ↑y ^ 2) / (2 * width b z))

private theorem dx {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
    HasDerivAt (fun t => gaussian b k t y z)
      (-↑k * ↑x / width b z * gaussian b k x y z) x := by
  have h := (((((hasDerivAt_id' x).ofReal_comp.pow 2).add_const ((y : ℂ)^2)).const_mul
    (-(k : ℂ))).div_const (2 * width b z)).cexp
  have hw := width_ne hb z
  unfold gaussian
  convert h.const_mul ((b : ℂ) / width b z) using 1
  norm_num
  field_simp

private theorem dxx {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
    deriv (fun t => deriv (fun u => gaussian b k u y z) t) x =
      (-↑k / width b z + (↑k * ↑x / width b z)^2) * gaussian b k x y z := by
  simp_rw [(dx hb k _ y z).deriv]
  have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (-(k : ℂ))).div_const
    (width b z)).fun_mul (dx hb k x y z)
  rw [h.deriv]
  push_cast
  ring

private theorem dz {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
    HasDerivAt (gaussian b k x y)
      ((-I / width b z + I * k * (↑x ^ 2 + ↑y ^ 2) / (2 * width b z ^ 2)) *
        gaussian b k x y z) z := by
  have hw := width_ne hb z
  have dw : HasDerivAt (width b) I z := by
    simpa only [ofReal_one, mul_one] using! (((hasDerivAt_id' z).ofReal_comp.const_mul I).const_add (b : ℂ))
  have h := ((hasDerivAt_const z (b : ℂ)).fun_div dw hw).mul
    (((hasDerivAt_const z (-(k : ℂ) * ((x : ℂ)^2 + (y : ℂ)^2))).fun_div
      (dw.const_mul 2) (mul_ne_zero two_ne_zero hw)).cexp)
  unfold gaussian
  convert h using 1
  field_simp
  ring

/-- The Gaussian solves Δ⊥u + 2ik ∂z u = 0 everywhere, including the waist.
All derivatives are with respect to real spatial coordinates. -/
theorem gaussian_pde {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
    deriv (fun t => deriv (fun u => gaussian b k u y z) t) x +
    deriv (fun t => deriv (fun u => gaussian b k x u z) t) y +
    2 * I * k * deriv (gaussian b k x y) z = 0 := by
  have flip (u : ℝ) : gaussian b k x u z = gaussian b k u x z := by
    unfold gaussian
    rw [add_comm ((x : ℂ)^2)]
  rw [dxx hb, (dz hb k x y z).deriv]
  have eq : (fun u => gaussian b k x u z) = (fun u => gaussian b k u x z) := funext flip
  rw [eq, dxx hb, ← flip y]
  have hw := width_ne hb z
  field_simp
  ring_nf
  simp [I_sq]

/-- Physical intensity. The 1/e² radius squared is 2(b²+z²)/(kb), twice
the waist value after one Rayleigh range. -/
theorem gaussian_intensity {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
    ‖gaussian b k x y z‖^2 =
      b^2/(b^2+z^2) * Real.exp (-k*b*(x^2+y^2)/(b^2+z^2)) := by
  have hw : normSq (width b z) = b^2+z^2 := by simp [normSq_apply, width]; ring
  rw [gaussian, norm_mul, mul_pow, norm_div, div_pow, norm_real, Real.norm_eq_abs,
    sq_abs, Complex.sq_norm, hw, norm_exp, sq (Real.exp _), ← Real.exp_add]
  congr 2
  rw [div_re, map_mul, hw]
  simp [width, pow_two]
  have : 0 < b^2+z^2 := by positivity
  field_simp
  ring

/-- The reciprocal q of the Gaussian in the Etalon convention. -/
def curvature (b z : ℝ) : ℂ := conj (I / width b z)

/-- Express the transverse phase and attenuation in terms of the same
reciprocal parameter that the cavity round trip acts on. -/
theorem gaussian_curvature (b k x y z : ℝ) :
    gaussian b k x y z = b / width b z *
      exp (I * k * conj (curvature b z) * (↑x ^ 2 + ↑y ^ 2) / 2) := by
  rw [gaussian, curvature, starRingEnd_apply, starRingEnd_apply, star_star]
  congr 2
  ring_nf
  simp [I_sq]
  ring

/-- Translation by L metres is exactly the free-space ABCD map on 1/q. -/
theorem free_curvature {b : ℝ} (hb : 0 < b) (L z : ℝ) :
    let M := Etalon.free L
    let q := curvature b z
    (M 1 0 + (M 1 1 : ℂ) * q) / (M 0 0 + (M 0 1 : ℂ) * q) = curvature b (z+L) := by
  have h := width_ne hb z
  have h' := width_ne hb (z+L)
  have e : width b z + L * I = width b (z+L) := by unfold width; push_cast; ring
  have k : 1 + (L : ℂ) * (I / width b z) ≠ 0 := by
    rw [← mul_div_assoc, ← div_self h, ← add_div, e]
    exact div_ne_zero h' h
  simp [Etalon.free, curvature]
  apply (conj : ℂ →+* ℂ).injective
  simp only [map_div₀, map_add, map_one, map_mul, conj_ofReal, map_neg, conj_I, neg_neg, starRingEnd_self_apply]
  rw [div_eq_iff k]
  field_simp
  rw [← e]
  ring

/-- The exact scalar Helmholtz residual after removing a forward carrier.
Along one axial line U is the envelope and W its transverse Laplacian
at the evaluation point. Factoring out the carrier leaves exactly one
term beyond the paraxial equation, the second axial derivative. -/
theorem envelope_residual (U : ℝ → ℂ) (k z : ℝ) (W : ℂ)
    (du : Differentiable ℝ U) (ddu : DifferentiableAt ℝ (deriv U) z) :
    let c (s : ℝ) := exp (I * (↑(s*k) : ℂ))
    deriv (deriv (fun s => c s * U s)) z + c z * W + (k : ℂ)^2 * (c z * U z) =
      c z * (W + 2 * I * k * deriv U z + deriv (deriv U) z) := by
  intro c
  have dc (s : ℝ) : HasDerivAt c (I*k*c s) s := by
    convert ((((hasDerivAt_id' s).mul_const k).ofReal_comp).const_mul I).cexp using 1
    unfold c
    push_cast
    ring
  have d : deriv (fun s => c s * U s) =
      fun s => I*k*c s * U s + c s * deriv U s :=
    funext fun s => ((dc s).fun_mul (du s).hasDerivAt).deriv
  have h := (((dc z).const_mul (I*k)).fun_mul (du z).hasDerivAt).add
    ((dc z).fun_mul ddu.hasDerivAt)
  rw [d]
  have e := h.deriv
  simp only [Pi.add_def] at e
  rw [e]
  linear_combination ((k : ℂ)^2 * c z * U z) * I_sq

/-- For transverse Laplacian eigenvalue −p, the paraxial envelope
equation uniquely gives the multiplier used by `propagation_error` after
restoring the carrier. L is in metres and k > 0 in rad/m. -/
theorem paraxial_transfer {k L p : ℝ} (hk : 0 < k) (hl : 0 ≤ L)
    (U : ℝ → ℂ) (du : ∀ z ∈ Set.Icc 0 L, DifferentiableAt ℝ U z)
    (pde : ∀ z ∈ Set.Icc 0 L, -(p : ℂ) * U z + 2 * I * k * deriv U z = 0) :
    exp (I * (↑(L*k) : ℂ)) * U L =
      exp (I * (↑(L*(k-p/(2*k))) : ℂ)) * U 0 := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have h : ∀ z ∈ Set.Icc 0 L, HasDerivAt U ((-I * p / (2*k)) * U z) z := by
    intro z hz
    apply (du z hz).hasDerivAt.congr_deriv
    have ne : 2*I*(k : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk'
    apply mul_left_cancel₀ ne
    field_simp
    linear_combination -I * pde z hz + (2 * (k : ℂ) * deriv U z) * I_sq
  rw [MaxwellSlab.transport U _ L hl h, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

end PhyslibElectromagnetism.Paraxial
