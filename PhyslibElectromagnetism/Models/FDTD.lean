/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Continuum balances for one-dimensional dispersive propagation

In a right-handed frame let z be position in metres, t time in seconds.
The only field components are Eₓ in V/m, Hᵧ in A/m and Pₓ in C/m².
The signed Poynting flux along +z is Eₓ Hᵧ in W/m². Use absolute,
time-independent background permittivity ε and permeability μ. The
polarisation current is J = ∂ₜP in A/m² and I is an impressed current
density along x in A/m². The oscillator coupling κ is ε₀ times its strength.

These are local differential identities in a smooth region. They do not
assume global smoothness at an interface or address a discrete time step.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.FDTD

/-- Instantaneous energy density in J/m³, with electric and magnetic
field terms and one Lorentz or Drude storage term. -/
def density (ε μ ω₀ κ E H P J : ℝ) :=
  (ε*E^2 + μ*H^2 + (J^2 + ω₀^2*P^2)/κ) / 2

/-- The spatial flux derivative follows from the two spatial slices at
the observation time. -/
theorem flux_derivative (E H : ℝ → ℝ) (z Ez Hz : ℝ)
    (he : HasDerivAt E Ez z) (hh : HasDerivAt H Hz z) :
    HasDerivAt (fun x => E x * H x) (Ez * H z + E z * Hz) z :=
  he.mul hh

/-- Maxwell and a polarisation oscillator with positive ε, μ and κ give
the negative flux divergence, source work and damping terms in the
energy derivative. Ez and Hz are the spatial derivatives at this event.
For passive damping choose γ ≥ 0. -/
theorem energy_rate (E H P J : ℝ → ℝ) (ε μ ω₀ γ κ t Ez Hz I : ℝ)
    (hε : 0 < ε) (hμ : 0 < μ) (hκ : 0 < κ)
    (he : HasDerivAt E ((-Hz - J t - I)/ε) t)
    (hh : HasDerivAt H (-Ez/μ) t)
    (hp : HasDerivAt P (J t) t)
    (hj : HasDerivAt J (κ*E t - γ*J t - ω₀^2*P t) t) :
    HasDerivAt (fun s => density ε μ ω₀ κ (E s) (H s) (P s) (J s))
      (-(Ez*H t + E t*Hz) - E t*I - γ*(J t)^2/κ) t := by
  have field := ((he.pow 2).const_mul ε).add ((hh.pow 2).const_mul μ)
  have matter := ((hj.pow 2).add ((hp.pow 2).const_mul (ω₀^2))).div_const κ
  refine ((field.add matter).div_const 2).congr_deriv ?_
  field_simp
  ring

/-- In a nondispersive source-free medium a unit-direction travelling
profile F(t − z/v) with v > 0 and Z = μv solves both curl equations when
ε μ v² = 1. The given derivative is at the retarded time. -/
theorem travelling (F : ℝ → ℝ) (ε μ v t z slope : ℝ)
    (hμ : 0 < μ) (hv : 0 < v) (speed : ε*μ*v^2 = 1)
    (profile : HasDerivAt F slope (t - z/v)) :
    HasDerivAt (fun x => F (t - x/v)/(μ*v)) (-ε*slope) z ∧
    HasDerivAt (fun x => F (t - x/v)) (-μ*(slope/(μ*v))) z ∧
    HasDerivAt (fun s => F (s - z/v)) slope t ∧
    HasDerivAt (fun s => F (s - z/v)/(μ*v)) (slope/(μ*v)) t := by
  have space := profile.comp z (((hasDerivAt_id' z).div_const v).const_sub t)
  have time : HasDerivAt (fun s => F (s - z/v)) slope t :=
    (profile.comp t ((hasDerivAt_id' t).sub_const (z/v))).congr_deriv (mul_one slope)
  refine ⟨(space.div_const (μ*v)).congr_deriv ?_, space.congr_deriv ?_,
    time, time.div_const (μ*v)⟩
  · field_simp
    linear_combination slope * speed
  · field_simp

end PhyslibElectromagnetism.FDTD
