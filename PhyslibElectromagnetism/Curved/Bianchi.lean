/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Axisymmetric Bianchi I with an ideal magnetofluid

Use c = G = 1, unit baryon rest mass, Gaussian charge and signature
(−,+,+,+). A field pointing along z contributes positive transverse
pressure and longitudinal tension. The two expansion rates therefore
evolve differently. Use the spatial Einstein equations as evolution
equations and propagate the temporal constraint separately.

The polynomial system below uses no division by the expansion rates
or by the magnetic field. The fluid pressure is (γ−1)U, where U is
the internal energy density. The coordinate calculation checks this
reduction against the spacetime equations.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

/-- Proper-time data in order A, D, H, K, n, U, B. The metric is
diag(−1,A²,A²,D²). H and K are the logarithmic derivatives of A and D,
and B is signed magnetic strength in the fluid rest frame. -/
abbrev State := Fin 7 → ℝ

/-- Positive scale factors, baryon density and internal energy.
Neither expansion nor the sign of the field is restricted. -/
def Physical (x : State) : Prop := 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 4 ∧ 0 < x 5

/-- Comoving coordinate volume per unit coordinate cell. -/
def volume (x : State) := x 0 ^ 2 * x 1

/-- Fluid expansion in proper time. -/
def theta (x : State) := 2*x 2 + x 3

/-- Gamma-law thermal pressure. -/
def pressure (γ : ℝ) (x : State) := (γ - 1) * x 5

/-- Proper energy density, including the baryon rest energy. -/
def energy (x : State) := x 4 + x 5

/-- The material equation of state uses the same total energy convention
as the comoving energy and entropy equations. -/
theorem gas (γ : ℝ) (x : State) : pressure γ x = (γ-1) * (energy x - x 4) := by
  simp [pressure, energy]

/-- Einstein Hamiltonian constraint residual G₀₀ − 8π T₀₀, including
the Maxwell energy density B²/(8π). -/
def constraint (x : State) :=
  x 2 ^ 2 + 2*x 2*x 3 - 8*Real.pi * energy x - x 6 ^ 2

/-- Change of transverse expansion as determined by longitudinal stress. -/
def dh (γ : ℝ) (x : State) :=
  (-3 * x 2 ^ 2 - 8*Real.pi * pressure γ x + x 6 ^ 2) / 2

/-- Change of axial expansion from the transverse stress. -/
def dk (γ : ℝ) (x : State) :=
  -dh γ x - x 2 ^ 2 - x 2*x 3 - x 3 ^ 2 - 8*Real.pi * pressure γ x - x 6 ^ 2

/-- Einstein evolution, baryon and energy balance, and ideal induction. -/
def rhs (γ : ℝ) (x : State) : State :=
  ![x 2*x 0, x 3*x 1, dh γ x, dk γ x, -theta x*x 4, -γ*theta x*x 5, -2*x 2*x 6]

/-- Differential equation at a proper time. -/
def Evolves (γ : ℝ) (f : ℝ → State) (t : ℝ) :=
  HasDerivAt f (rhs γ (f t)) t

/-- The autonomous vector field is C¹ for all real data. -/
theorem smooth (γ : ℝ) : ContDiff ℝ 1 (rhs γ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rhs, dh, dk, theta, pressure] <;> fun_prop

/-- The positive domain is open in the state norm. -/
theorem physical_open : IsOpen {x | Physical x} := by
  have hp (i : Fin 7) : IsOpen {x : State | 0 < x i} :=
    isOpen_lt continuous_const (continuous_apply i)
  exact (hp 0).inter ((hp 1).inter ((hp 4).inter (hp 5)))

variable {γ t a b t₀ : ℝ} {f g : ℝ → State}

/-- The seven scalar equations are the components of the Banach-space
derivative used by the existence and uniqueness argument. -/
theorem evolves_iff : Evolves γ f t ↔
    HasDerivAt (fun s => f s 0) (f t 2*f t 0) t ∧
    HasDerivAt (fun s => f s 1) (f t 3*f t 1) t ∧
    HasDerivAt (fun s => f s 2) (dh γ (f t)) t ∧
    HasDerivAt (fun s => f s 3) (dk γ (f t)) t ∧
    HasDerivAt (fun s => f s 4) (-theta (f t)*f t 4) t ∧
    HasDerivAt (fun s => f s 5) (-γ*theta (f t)*f t 5) t ∧
    HasDerivAt (fun s => f s 6) (-2*f t 2*f t 6) t := by
  rw [Evolves, hasDerivAt_pi]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩
  · rintro ⟨hA, hD, hH, hK, hn, hU, hB⟩ i
    fin_cases i
    · exact hA
    · exact hD
    · exact hH
    · exact hK
    · exact hn
    · exact hU
    · exact hB

/-- Volume expansion from the two scale factor equations. -/
theorem volume_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => volume (f s)) (theta (f t) * volume (f t)) t := by
  obtain ⟨hA, hD, _⟩ := evolves_iff.mp h
  convert (hA.pow 2).mul hD using 1
  · rfl
  simp [volume, theta]
  ring

/-- Unforced fluid energy equation from baryon and internal energy evolution. -/
theorem energy_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => energy (f s)) (-(energy (f t) + pressure γ (f t)) * theta (f t)) t := by
  obtain ⟨_, _, _, _, hn, hU, _⟩ := evolves_iff.mp h
  convert hn.add hU using 1
  · rfl
  unfold energy pressure
  ring

/-- Constraint propagation is homogeneous even for data which violate
the initial constraint. -/
theorem constraint_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => constraint (f s)) (-theta (f t)*constraint (f t)) t := by
  obtain ⟨_, _, hH, hK, _, _, hB⟩ := evolves_iff.mp h
  convert (((hH.pow 2).add ((hH.const_mul 2).mul hK)).sub
    ((energy_rate h).const_mul (8*Real.pi))).sub (hB.pow 2) using 1
  · rfl
  simp [theta, constraint, dk, dh]
  ring

/-- Baryons per coordinate cell are conserved. -/
theorem baryon_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => volume (f s) * f s 4) 0 t := by
  obtain ⟨_, _, _, _, hn, _⟩ := evolves_iff.mp h
  convert (volume_rate h).mul hn using 1
  ring

/-- The magnetic flux through every comoving coordinate square is frozen. -/
theorem flux_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => f s 0 ^ 2 * f s 6) 0 t := by
  obtain ⟨hA, _, _, _, _, _, hB⟩ := evolves_iff.mp h
  convert (hA.pow 2).mul hB using 1
  norm_num
  ring

private theorem invariant {q : ℝ → ℝ}
    (h : ∀ s ∈ Ioo a b, HasDerivAt q 0 s) (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    q t = q t₀ := by
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hs => (h _ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (h _ hs).deriv) ht h₀

/-- Weighted Hamiltonian residual, baryon count and frozen magnetic
flux have their initial values on the whole solution interval. -/
theorem conservation (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    volume (f t) * constraint (f t) = volume (f t₀) * constraint (f t₀) ∧
    volume (f t) * f t 4 = volume (f t₀) * f t₀ 4 ∧
    f t 0 ^ 2 * f t 6 = f t₀ 0 ^ 2 * f t₀ 6 := by
  refine ⟨invariant (q := fun s => volume (f s) * constraint (f s)) ?_ h₀ ht,
    invariant (fun s hs => baryon_rate (hf s hs)) h₀ ht,
    invariant (fun s hs => flux_rate (hf s hs)) h₀ ht⟩
  intro s hs
  convert (volume_rate (hf s hs)).mul (constraint_rate (hf s hs)) using 1
  ring

/-- Only one initial Hamiltonian condition is needed. -/
theorem propagate (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) (hp : Physical (f t))
    (hc : constraint (f t₀) = 0) : constraint (f t) = 0 := by
  have he := (conservation hf h₀ ht).1
  rw [hc, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (pow_ne_zero 2 hp.1.ne') hp.2.1.ne')

end PhyslibElectromagnetism.Curved.Bianchi
