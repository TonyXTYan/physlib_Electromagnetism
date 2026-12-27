/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local material, flux and phase laws for transformation optics

J is the Jacobian of an orientation-preserving map from virtual to
physical Cartesian coordinates in metres, at a smooth regular point.
T is a relative electric or magnetic tensor. The physical electric
field, magnetic field and wave covector pull back by Jᵀ. The cross
product uses right-handed Cartesian axes. Real field components are
instantaneous or a single quadrature of exp(+iωt). For mean power,
sum the two quadrature cross products and divide by two.

These local identities exclude the singular surface of an ideal cloak.
They do not impose boundary conditions or establish global invisibility.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Transformation
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Relative material tensor in the new frame. Use on regular Jacobians. -/
def push (J T : Matrix n n ℝ) : Matrix n n ℝ := J.det⁻¹ • (J * T * Jᵀ)

/-- Pushing a material through two coordinate maps agrees with the
Jacobian of their composite, in the order J then K. -/
theorem compose (J K T : Matrix n n ℝ) :
    push K (push J T) = push (K * J) T := by
  simp only [push, Matrix.det_mul, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_inv]

/-- Pulling the physical field E back to virtual space and then applying
the original constitutive law gives the same physical displacement after
the flux transformation J/det J. The formula works for either E or H. -/
theorem constitutive (J T : Matrix n n ℝ) (E : n → ℝ) :
    push J T *ᵥ E = J.det⁻¹ • (J *ᵥ (T *ᵥ (Jᵀ *ᵥ E))) := by
  rw [push, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- A nonsingular positive Jacobian transports virtual covectors by
inverse transpose, including the spatial phase gradient in rad/m. -/
theorem pullback (J : Matrix n n ℝ) (hJ : 0 < J.det) (k : n → ℝ) :
    Jᵀ *ᵥ ((Jᵀ)⁻¹ *ᵥ k) = k := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr hJ.ne'

/-- The local phase increment is unchanged when the wave covector and
the ray tangent transform contragrediently. -/
theorem phase (J : Matrix n n ℝ) (hJ : 0 < J.det) (k v : n → ℝ) :
    ((Jᵀ)⁻¹ *ᵥ k) ⬝ᵥ (J *ᵥ v) = k ⬝ᵥ v := by
  rw [← Matrix.dotProduct_transpose_mulVec, pullback J hJ, dotProduct_comm]

/-- The energy pairing between field and displacement acquires precisely
the inverse volume factor. For real symmetric nondispersive materials
this gives the scaling of the quadratic stored energy. -/
theorem pairing (J T : Matrix n n ℝ) (hJ : 0 < J.det) (E : n → ℝ) :
    J.det * (E ⬝ᵥ (push J T *ᵥ E)) = (Jᵀ *ᵥ E) ⬝ᵥ (T *ᵥ (Jᵀ *ᵥ E)) := by
  rw [constitutive, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hJ.ne',
    ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- The virtual Poynting vector Eᵥ × Hᵥ maps by J/det J to the physical
one. The same identity transports the cross products in the plane-wave
curl equations. Here E and H are physical fields in V/m and A/m. -/
theorem poynting (J : Matrix (Fin 3) (Fin 3) ℝ) (E H : Fin 3 → ℝ) :
    J *ᵥ ((Jᵀ *ᵥ E) ⨯₃ (Jᵀ *ᵥ H)) = J.det • (E ⨯₃ H) := by
  have aux (x : Fin 3 → ℝ) :
      x ⬝ᵥ (J *ᵥ ((Jᵀ *ᵥ E) ⨯₃ (Jᵀ *ᵥ H))) = x ⬝ᵥ (J.det • (E ⨯₃ H)) := by
    have rows : ![Jᵀ *ᵥ x, Jᵀ *ᵥ E, Jᵀ *ᵥ H] = Matrix.of ![x, E, H] * J := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, triple_product_eq_det,
      rows, Matrix.det_mul, dotProduct_smul, smul_eq_mul, triple_product_eq_det, mul_comm]
    rfl
  funext i
  simpa only [single_one_dotProduct] using aux (Pi.single i 1)

/-- A cylindrical ideal cloak maps virtual R to r = a + mR with radial,
azimuthal and axial stretches m, r/R and 1. At any interior point the
two in-plane principal responses are reciprocal. -/
theorem cylinder (a m R r : ℝ) (hm : 0 < m) (hR : 0 < R) (hr : 0 < r)
    (shape : r = a + m*R) :
    m^2 / (m*(r/R)) = (r-a)/r ∧
    (r/R)^2 / (m*(r/R)) = r/(r-a) ∧
    1 / (m*(r/R)) = (r-a)/(m^2*r) := by
  have h : r-a = m*R := by rw [shape]; ring
  rw [h]
  constructor
  · field_simp
  constructor <;> field_simp

/-- Inside a spherical concentrator an isotropic compression by 0 < s < 1
increases the axial Poynting flux density. The reduced cross-section
restores the incoming total power. -/
theorem concentration (s P : ℝ) (hs : 0 < s) (hc : s < 1) (hP : 0 < P) :
    P < s*P/s^3 ∧ s^2 * (s*P/s^3) = P := by
  constructor
  · rw [lt_div_iff₀ (by positivity), mul_comm s P, mul_lt_mul_iff_right₀ hP]
    have h : s*s < 1 := (mul_lt_of_lt_one_right hs hc).trans hc
    calc
      _ = s*(s*s) := by ring
      _ < s := mul_lt_of_lt_one_right hs h
  · field_simp

end PhyslibElectromagnetism.Transformation
