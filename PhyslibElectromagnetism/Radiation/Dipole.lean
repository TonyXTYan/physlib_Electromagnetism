/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Directivity of a short electric dipole

Assume the radiation-zone field of one linearly polarised Hertzian dipole in
homogeneous isotropic lossless space. Remove the common nonzero complex scale
and use the transverse projection of the unit dipole axis p along a unit ray u.
Power per steradian is then normalised to the broadside value. The polar angle
θ in radians is measured from p. No near-field, source singularity or finite
wire model is included. The projection law is the input to this calculation.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Dipole

open Real

/-- Dimensionless electric far-field factor for real Cartesian axes p and u. -/
noncomputable def transverse (p u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  p - (p ⬝ᵥ u) • u

/-- For a unit observation direction the projected field is transverse. -/
theorem perpendicular (p u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    transverse p u ⬝ᵥ u = 0 := by
  simp [transverse, hu]

/-- Normalised power as a function of polar angle, independent of azimuth. -/
noncomputable def pattern (θ : ℝ) : ℝ := sin θ ^ 2

/-- Unit dipole and ray with mutual angle θ give the sine-squared intensity. -/
theorem projection_power (p u : Fin 3 → ℝ) (θ : ℝ)
    (hp : p ⬝ᵥ p = 1) (hu : u ⬝ᵥ u = 1) (hθ : p ⬝ᵥ u = cos θ) :
    transverse p u ⬝ᵥ transverse p u = pattern θ := by
  simp only [transverse, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hp, hu, dotProduct_comm u p, hθ, pattern]
  linarith [sin_sq_add_cos_sq θ]

/-- Broadside attains the global maximum. The two axial directions are nulls. -/
theorem broadside_peak (θ : ℝ) :
    0 ≤ pattern θ ∧ pattern θ ≤ 1 ∧ pattern (π/2) = 1 ∧ pattern 0 = 0 ∧ pattern π = 0 := by
  refine ⟨sq_nonneg _, ?_, by simp [pattern], by simp [pattern], by simp [pattern]⟩
  unfold pattern
  linarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]

/-- Mean over solid angle. Azimuth integration contributes 2π to the
integral over 4π steradians. The factor sin θ is the polar area weight. -/
noncomputable def mean : ℝ :=
  (∫ θ in (0 : ℝ)..π, pattern θ * sin θ) / 2

/-- The exact normalised spherical mean is two thirds. -/
theorem mean_eq : mean = 2 / 3 := by
  unfold mean pattern
  simp only [← pow_succ]
  norm_num [integral_sin_pow_three]

/-- Peak linear directivity is three halves, independent of the removed scale. -/
theorem directivity : pattern (π/2) / mean = 3 / 2 := by
  rw [mean_eq]
  norm_num [pattern]

end PhyslibElectromagnetism.Dipole
