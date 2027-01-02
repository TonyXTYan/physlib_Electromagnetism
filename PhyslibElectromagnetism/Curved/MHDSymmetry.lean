/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDCausal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Equivalence of the symmetrised principal equations

Testing with all amplitudes recovers each original principal equation.
The velocity and magnetic tests may be chosen equal to the equation
residuals. The construction retains the zero-frequency modes.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

variable {U : Background} {n : Vec} {A : Amplitude} {σ : ℝ}

/-- The symmetric pair represents the entire principal system, including
the stationary entropy mode. -/
theorem mode_iff :
    Mode U n A σ ↔ ∀ D, σ * energy U D A = transport U n D A := by
  refine ⟨Mode.test, fun h => ?_⟩
  have hp := h ⟨1,0,0,0⟩
  have hs := h ⟨0,0,0,1⟩
  have hz : induction n 0 U.B = 0 := by funext j; simp [induction]
  simp [energy, transport, hz] at hp hs
  refine ⟨?_, ?_, ?_, mul_eq_zero.mpr hs⟩
  · have hk := U.positive
    field_simp at hp
    linarith
  · have he (u : Vec) : u ⬝ᵥ (σ • inertia U.w U.B A.v - force U.B n A.p A.b) = 0 := by
      have hh := h ⟨0,u,0,0⟩
      simp [energy, transport] at hh
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, inertia_pair, force_pair]
      linarith
    have hv := dotProduct_eq_zero (σ • inertia U.w U.B A.v - force U.B n A.p A.b)
      (fun u => (dotProduct_comm _ _).trans (he u))
    exact fun j => congrFun (sub_eq_zero.mp hv) j
  · have he (u : Vec) : u ⬝ᵥ (σ • A.b - induction n A.v U.B) = 0 := by
      have hh := h ⟨0,0,u,0⟩
      simp [energy, transport, hz] at hh
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      field_simp at hh
      linarith
    have hb := dotProduct_eq_zero (σ • A.b - induction n A.v U.B)
      (fun u => (dotProduct_comm _ _).trans (he u))
    exact fun j => congrFun (sub_eq_zero.mp hb) j

/-- Eight components in pressure, velocity, magnetic, entropy order. -/
abbrev Columns := ℝ × Vec × Vec × ℝ

/-- Convert a column of the linear system to its physical amplitude. -/
def decode (u : Columns) : Amplitude := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2⟩

/-- A nonzero column yields a nontrivial amplitude. -/
theorem active {u : Columns} (h : u ≠ 0) : Active (decode u) := by
  unfold Active decode
  contrapose! h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

/-- Additivity of the time form in its first variable. -/
theorem energy_add (U : Background) (u v z : Columns) :
    energy U (decode (u+v)) (decode z) =
      energy U (decode u) (decode z) + energy U (decode v) (decode z) := by
  simp [energy, decode, add_dotProduct]
  ring

/-- Homogeneity of the time form. -/
theorem energy_scale (U : Background) (r : ℝ) (u z : Columns) :
    energy U (decode (r • u)) (decode z) = r * energy U (decode u) (decode z) := by
  simp [energy, decode, smul_dotProduct]
  ring

/-- Additivity of the flux form in its first variable. -/
theorem transport_add (U : Background) (n : Vec) (u v z : Columns) :
    transport U n (decode (u+v)) (decode z) =
      transport U n (decode u) (decode z) + transport U n (decode v) (decode z) := by
  have he (a b : Vec) : induction n (a+b) U.B = induction n a U.B + induction n b U.B := by
    funext j
    simp [induction, dotProduct_add]
    ring
  simp [transport, decode, he, dotProduct_add, add_dotProduct]
  ring

/-- Homogeneity of the flux form. -/
theorem transport_scale (U : Background) (n : Vec) (r : ℝ) (u z : Columns) :
    transport U n (decode (r • u)) (decode z) = r * transport U n (decode u) (decode z) := by
  have he (a : Vec) : induction n (r • a) U.B = r • induction n a U.B := by
    funext j
    simp [induction, dotProduct_smul]
    ring
  simp [transport, decode, he, dotProduct_smul, smul_dotProduct]
  ring


end PhyslibElectromagnetism.Curved.MHD
