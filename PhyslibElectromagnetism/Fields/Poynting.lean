/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Ring

/-!
# Local energy balance in a linear medium

In a fixed right-handed Cartesian frame use real instantaneous fields E (V/m)
and H (A/m), time in seconds and position in metres. At the observation point
take scalar, time-independent permittivity ε (F/m) and permeability μ (H/m).
The current density J (A/m²) excludes displacement current. Positive E · J
means work done by the field on matter. No assumption of a potential is needed.

The curl equations hold at a single event. For example, spatially uniform
E(t) = E₀ + t v, constant H and J = −ε v satisfy both, even for nonzero v.
The spatial fields at the observation time must be differentiable everywhere
as required by `Space.div_cross`. This excludes singular sources and jumps.
No integration over a boundary or time averaging is performed.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Poynting

open Space Matrix

local notation "Vec" => EuclideanSpace ℝ (Fin 3)

/-- Energy per volume (J/m³) for real fields in a linear isotropic medium. -/
noncomputable def density (ε μ : ℝ) (E H : Vec) : ℝ :=
  ε / 2 * ‖E‖ ^ 2 + μ / 2 * ‖H‖ ^ 2

/-- Nonnegative permittivity and permeability imply nonnegative field energy. -/
theorem density_nonneg {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (E H : Vec) :
    0 ≤ density ε μ E H := by
  unfold density
  exact add_nonneg (mul_nonneg (div_nonneg hε zero_le_two) (sq_nonneg _))
    (mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _))

variable {E H : ℝ → Space 3 → Vec} {t : ℝ} {x : Space 3}
  {ε μ : ℝ} {Et Ht J : Vec}

/-- Poynting's theorem (W/m³). Assume differentiable spatial slices and time
derivatives at the event, Faraday's law and Ampère's law with displacement
current. The time derivative of stored energy equals minus the divergence of
E × H minus work on matter. The identity needs no sign condition on ε or μ. -/
theorem local_balance (hE : Differentiable ℝ (E t)) (hH : Differentiable ℝ (H t))
    (dE : HasDerivAt (fun s => E s x) Et t) (dH : HasDerivAt (fun s => H s x) Ht t)
    (faraday : (∇ ⨯ E t) x = (-μ) • Ht) (ampere : (∇ ⨯ H t) x = J + ε • Et) :
    HasDerivAt (fun s => density ε μ (E s x) (H s x))
      (-(∇ ⬝ (fun y => E t y ⨯ₑ₃ H t y)) x - inner ℝ (E t x) J) t := by
  have flux := Space.div_cross (E t) (H t) hE hH x
  rw [faraday, ampere, inner_add_right, real_inner_smul_right, real_inner_smul_right] at flux
  rw [flux, show -( -μ * inner ℝ (H t x) Ht -
      (inner ℝ (E t x) J + ε * inner ℝ (E t x) Et)) - inner ℝ (E t x) J =
      ε / 2 * (2 * inner ℝ (E t x) Et) + μ / 2 * (2 * inner ℝ (H t x) Ht) by ring]
  exact (dE.norm_sq.const_mul (ε / 2)).add (dH.norm_sq.const_mul (μ / 2))

/-- In a conductor with only Ohmic current σ E and σ ≥ 0 (S/m), the time
derivative plus outward flux divergence is nonpositive. Inward flux can
still raise the local stored energy. Regularity and Faraday are as above. -/
theorem ohmic_dissipation {σ : ℝ} (hσ : 0 ≤ σ)
    (hE : Differentiable ℝ (E t)) (hH : Differentiable ℝ (H t))
    (dE : HasDerivAt (fun s => E s x) Et t) (dH : HasDerivAt (fun s => H s x) Ht t)
    (faraday : (∇ ⨯ E t) x = (-μ) • Ht) (ampere : (∇ ⨯ H t) x = σ • E t x + ε • Et) :
    _root_.deriv (fun s => density ε μ (E s x) (H s x)) t +
      (∇ ⬝ (fun y => E t y ⨯ₑ₃ H t y)) x ≤ 0 := by
  rw [(local_balance hE hH dE dH faraday ampere).deriv, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sub_add_eq_add_sub, neg_add_cancel, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hσ (sq_nonneg _))

end PhyslibElectromagnetism.Poynting
