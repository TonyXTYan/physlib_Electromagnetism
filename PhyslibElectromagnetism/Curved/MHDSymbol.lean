/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDVariation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Symmetrising the three-dimensional ideal magnetofluid symbol

Freeze an orthonormal frame at a comoving event. Use the local pressure
and entropy transport equations of Magnetofluid, the inertia and tension
derived from total stress, and the induction flux. Drop the term
proportional to magnetic divergence by the Gauss constraint. This
symmetric extension propagates that constraint.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

/-- A physical rest state. w is fluid enthalpy density, k is the
adiabatic bulk modulus (γp for a gamma-law gas). The sound speed
squared k/w lies strictly between zero and one. -/
structure Background where
  w : ℝ
  k : ℝ
  B : Vec
  positive : 0 < k
  causal : k < w

/-- Pressure, velocity, magnetic field and specific entropy increments. -/
structure Amplitude where
  p : ℝ
  v : Vec
  b : Vec
  s : ℝ

/-- Nontrivial characteristic amplitude, including the entropy mode. -/
def Active (A : Amplitude) := A.p ≠ 0 ∨ A.v ≠ 0 ∨ A.b ≠ 0 ∨ A.s ≠ 0

/-- Every γ = 2 gas with positive rest density and pressure admits
such a background, at any magnetic strength. -/
def gas {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (B : Vec) : Background :=
  ⟨ρ+2*p, 2*p, B, by positivity, by linarith⟩

/-- Plane-wave system in the rest frame. The momentum and Faraday
terms are those from the first variations of the physical fluxes. -/
def Mode (U : Background) (n : Vec) (A : Amplitude) (σ : ℝ) :=
  σ * A.p = U.k * (n ⬝ᵥ A.v) ∧
  (∀ j, σ * inertia U.w U.B A.v j = force U.B n A.p A.b j) ∧
  (∀ j, σ * A.b j = induction n A.v U.B j) ∧
  σ * A.s = 0

/-- The time form of the symmetrised system. -/
def energy (U : Background) (A D : Amplitude) :=
  A.p * D.p / U.k + U.w * (A.v ⬝ᵥ D.v) +
    ((A.v ⨯₃ U.B) ⬝ᵥ (D.v ⨯₃ U.B) + A.b ⬝ᵥ D.b) / (4*π) + A.s * D.s

/-- Flux form in the spatial direction n. -/
def transport (U : Background) (n : Vec) (A D : Amplitude) :=
  A.p * (n ⬝ᵥ D.v) + D.p * (n ⬝ᵥ A.v) +
    (A.b ⬝ᵥ induction n D.v U.B + D.b ⬝ᵥ induction n A.v U.B) / (4*π)

variable {U : Background} {n : Vec} {A D : Amplitude} {σ : ℝ}

/-- Symmetry of both the temporal and spatial forms in every direction. -/
theorem symmetric (U : Background) (n : Vec) (A D : Amplitude) :
    energy U A D = energy U D A ∧ transport U n A D = transport U n D A := by
  unfold energy transport
  rw [dotProduct_comm A.v D.v, dotProduct_comm (A.v ⨯₃ U.B) (D.v ⨯₃ U.B),
    dotProduct_comm A.b D.b]
  constructor <;> ring

/-- The inertia form includes the transverse magnetic kinetic energy. -/
theorem inertia_pair (w : ℝ) (B v u : Vec) :
    u ⬝ᵥ inertia w B v = w * (u ⬝ᵥ v) + (u ⨯₃ B) ⬝ᵥ (v ⨯₃ B) / (4*π) := by
  simp [inertia, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- The magnetic force is adjoint to induction on the constraint. -/
theorem force_pair (B n : Vec) (p : ℝ) (b u : Vec) :
    u ⬝ᵥ force B n p b = p * (n ⬝ᵥ u) + b ⬝ᵥ induction n u B / (4*π) := by
  simp [force, induction, dotProduct, Fin.sum_univ_three]
  ring

/-- Testing the principal equations against arbitrary perturbations
gives the symmetric generalised eigenvalue system. -/
theorem Mode.test (h : Mode U n A σ) (D : Amplitude) :
    σ * energy U D A = transport U n D A := by
  have hv : σ * (D.v ⬝ᵥ inertia U.w U.B A.v) = D.v ⬝ᵥ force U.B n A.p A.b := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_left_comm, h.2.1 i])
  have hb : σ * (D.b ⬝ᵥ A.b) = D.b ⬝ᵥ induction n A.v U.B := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_left_comm, h.2.2.1 i])
  rw [inertia_pair, force_pair] at hv
  have hp : σ * (D.p * A.p / U.k) = D.p * (n ⬝ᵥ A.v) := by
    rw [← mul_div_assoc, mul_left_comm, h.1]
    have hk := U.positive
    field_simp
  unfold energy transport
  rw [mul_add, mul_add, mul_add, hp, mul_left_comm σ D.s, h.2.2.2]
  linear_combination hv + hb / (4*π)

/-- Magnetic Gauss propagates. Every nonstationary mode automatically
has transverse magnetic perturbation. -/
theorem Mode.gauss (h : Mode U n A σ) : σ * (n ⬝ᵥ A.b) = 0 := by
  have hb : σ * (n ⬝ᵥ A.b) = n ⬝ᵥ induction n A.v U.B := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_left_comm, h.2.2.1 i])
  rw [hb]
  simp [dotProduct, induction, Fin.sum_univ_three]
  ring


end PhyslibElectromagnetism.Curved.MHD
