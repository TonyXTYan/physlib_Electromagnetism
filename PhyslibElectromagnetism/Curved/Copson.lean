/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The Copson electrostatic kernel in Schwarzschild spacetime

Use G = c = 1, Gaussian charge q, mass M, source radius b and z = cos θ.
The static charge lies on the polar axis. The spherical metric and
Coulomb sector are already available. The missing ingredient for an
off-centre source is the two-variable kernel below. We leave the
homogeneous monopole c free until imposing the Gauss flux condition.

The scalar potential is positive for a positive source with c = M.
The covector potential has the opposite sign, Aₜ = −Φ. We compute
both partial derivatives and verify the exact radial-angular balance
before lifting it to all four Maxwell equations.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson

/-- Squared separation in the static Green function. -/
def square (M b r z : ℝ) :=
  (r-M)^2 + (b-M)^2 - 2*(r-M)*(b-M)*z - M^2*(1-z^2)

/-- Positive square root of the separation polynomial. -/
def D (M b r z : ℝ) := Real.sqrt (square M b r z)

/-- Numerator of the Copson kernel. -/
def N (M b r z : ℝ) := (r-M)*(b-M) - M^2*z

/-- The dimensionful Copson kernel, without the monopole correction. -/
def kernel (M b r z : ℝ) := N M b r z / D M b r z

/-- Static potential with an arbitrary homogeneous Coulomb correction c. -/
def scalar (M b q c r z : ℝ) := q/b * ((kernel M b r z + c) / r)

/-- Outward radial electric field times r². The azimuthally averaged
flux through a sphere is half the integral of this function in z. -/
def radial (M b q c r z : ℝ) :=
  q/b * (kernel M b r z + c - r * (b*(b-2*M)*((b-M)-(r-M)*z) / D M b r z ^ 3))

/-- Meridional flux density with the sign of minus √(−g) Fᶿᵗ. -/
def meridional (M b q r z : ℝ) :=
  q/b * (r * (b*(b-2*M)) * ((1-z^2) / D M b r z ^ 3))

variable {M b r z : ℝ}

/-- Separation vanishes in the physical exterior only at the source.
This also covers the axis on any sphere of radius different from b. -/
theorem positive (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < r)
    (hz : z ≤ 1) (hs : r ≠ b ∨ z < 1) : 0 < square M b r z := by
  have h : 0 < 2*(r-M)*(b-M) - M^2*(1+z) := by
    have ha : M*M < (r-M)*(b-M) :=
      lt_trans (mul_lt_mul_of_pos_left (show M < b-M by linarith) hm)
        (mul_lt_mul_of_pos_right (by linarith) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg M)]
  rw [show square M b r z = (r-b)^2 + (1-z)*(2*(r-M)*(b-M) - M^2*(1+z))
    by unfold square; ring]
  rcases hs with hd | hlt
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
      (mul_nonneg (sub_nonneg.mpr hz) h.le)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hlt) h)

/-- The denominator is nonzero wherever the separation polynomial is positive. -/
theorem D_ne (h : 0 < square M b r z) : D M b r z ≠ 0 := (Real.sqrt_pos.2 h).ne'

/-- Algebraic reduction for the denominator on the regular set. -/
theorem D_sq (h : 0 < square M b r z) : D M b r z ^ 2 = square M b r z :=
  Real.sq_sqrt h.le

/-- Radial derivative of the square-root denominator. -/
theorem D_r (h : 0 < square M b r z) :
    HasDerivAt (fun t => D M b t z) (((r-M)-(b-M)*z) / D M b r z) r := by
  have e := (hasDerivAt_id' r).sub_const M
  have f : HasDerivAt (fun t => square M b t z) (2*((r-M)-(b-M)*z)) r := by
    unfold square
    apply ((((e.fun_pow 2).add_const ((b-M)^2)).sub
      (((e.const_mul 2).mul_const (b-M)).mul_const z)).sub_const (M^2*(1-z^2))).congr_deriv
    ring
  apply (f.sqrt h.ne').congr_deriv
  unfold D
  field_simp

/-- Angular derivative of the denominator in z = cos θ. -/
theorem D_z (h : 0 < square M b r z) :
    HasDerivAt (D M b r) (-kernel M b r z) z := by
  have e := hasDerivAt_id' z
  have f : HasDerivAt (square M b r) (-2*N M b r z) z := by
    unfold square
    apply (((e.const_mul (2*(r-M)*(b-M))).const_sub ((r-M)^2+(b-M)^2)).sub
      (((e.fun_pow 2).const_sub 1).const_mul (M^2))).congr_deriv
    unfold N
    ring
  apply (f.sqrt h.ne').congr_deriv
  unfold kernel D
  field_simp

/-- Radial derivative of the Copson kernel. -/
theorem kernel_r (h : 0 < square M b r z) :
    HasDerivAt (fun t => kernel M b t z)
      (b*(b-2*M)*((b-M)-(r-M)*z) / D M b r z ^ 3) r := by
  have e : HasDerivAt (fun t => N M b t z) (b-M) r := by
    simpa [N] using (((hasDerivAt_id' r).sub_const M).mul_const (b-M)).sub_const (M^2*z)
  apply (e.fun_div (D_r h) (D_ne h)).congr_deriv
  have hd := D_ne h
  field_simp
  rw [D_sq h]
  unfold N square
  ring

/-- Angular derivative of the Copson kernel. -/
theorem kernel_z (h : 0 < square M b r z) :
    HasDerivAt (kernel M b r)
      (r*(r-2*M)*(b*(b-2*M)) / D M b r z ^ 3) z := by
  have e : HasDerivAt (N M b r) (-(M^2)) z := by
    apply (((hasDerivAt_id' z).const_mul (M^2)).const_sub ((r-M)*(b-M))).congr_deriv
    simp
  apply (e.fun_div (D_z h) (D_ne h)).congr_deriv
  unfold kernel
  have hd := D_ne h
  field_simp
  rw [D_sq h]
  unfold N square
  ring

/-- Outward electric field obtained by differentiating the potential. -/
theorem scalar_r (q c : ℝ) (h : 0 < square M b r z) (hr : r ≠ 0) :
    HasDerivAt (fun t => scalar M b q c t z) (-(radial M b q c r z / r^2)) r := by
  apply ((((kernel_r h).add_const c).fun_div (hasDerivAt_id' r) hr).const_mul (q/b)).congr_deriv
  unfold radial
  ring

/-- Angular derivative of the corrected potential is independent of c. -/
theorem scalar_z (q c : ℝ) (h : 0 < square M b r z) (hr : r ≠ 0) :
    HasDerivAt (scalar M b q c r) (q/b * ((r-2*M)*(b*(b-2*M)) / D M b r z ^ 3)) z := by
  apply ((((kernel_z h).add_const c).div_const r).const_mul (q/b)).congr_deriv
  have hd := D_ne h
  field_simp

/-- Partial derivative of the radial flux component. -/
theorem radial_r (q c : ℝ) (h : 0 < square M b r z) :
    HasDerivAt (fun t => radial M b q c t z)
      (q/b * (r * (b*(b-2*M)) *
        ((z * D M b r z ^ 2 + 3*((b-M)-(r-M)*z)*((r-M)-(b-M)*z)) /
          D M b r z ^ 5))) r := by
  have hd := D_ne h
  have hf := (((((hasDerivAt_id' r).sub_const M).mul_const z).const_sub (b-M)).const_mul
    (b*(b-2*M))).fun_div ((D_r h).fun_pow 3) (pow_ne_zero 3 hd)
  apply ((((kernel_r h).add_const c).sub ((hasDerivAt_id' r).mul hf)).const_mul (q/b)).congr_deriv
  field_simp
  ring

/-- Angular derivative of the meridional flux density. -/
theorem meridional_z (q : ℝ) (h : 0 < square M b r z) :
    HasDerivAt (meridional M b q r)
      (q/b * (r * (b*(b-2*M)) *
        ((-2*z * D M b r z ^ 2 + 3*N M b r z*(1-z^2)) /
          D M b r z ^ 5))) z := by
  have hd := D_ne h
  have hf := (((hasDerivAt_id' z).fun_pow 2).const_sub 1).fun_div
    ((D_z h).fun_pow 3) (pow_ne_zero 3 hd)
  apply ((hf.const_mul (r * (b*(b-2*M)))).const_mul (q/b)).congr_deriv
  unfold kernel
  field_simp
  ring

/-- The vacuum Gauss equation. The radial and meridional terms cancel
after changing angular variables from θ to z = cos θ. -/
theorem balance (q c : ℝ) (h : 0 < square M b r z) :
    deriv (fun t => radial M b q c t z) r = deriv (meridional M b q r) z := by
  rw [(radial_r q c h).deriv, (meridional_z q h).deriv, D_sq h]
  unfold N square
  ring

end PhyslibElectromagnetism.Curved.Copson
