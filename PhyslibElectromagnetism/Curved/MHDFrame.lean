/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Adiabatic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relativistic fluid momentum and spatial stress in a local frame

Use an oriented orthonormal frame of signature (−,+,+,+), c = 1,
Gaussian charge and E = B × v. Recover the full momentum and spatial
flux of the ideal magnetofluid from the covariant total stress. Neither
the velocity nor the magnetic field is confined to a coordinate axis.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

/-- Spatial vectors in the oriented orthonormal frame. -/
abbrev Vec := Fin 3 → ℝ

/-- Covariant Faraday tensor with lab components E and B. -/
def tensor (E B : Vec) : Tensor :=
  Sum.elim (fun _ => Sum.elim (fun _ => 0) (fun j => -E j))
    (fun i => Sum.elim (fun _ => E i)
      (fun j => if j = i+1 then B (i+2) else if j = i+2 then -B (i+1) else 0))

/-- Contravariant four-velocity with time component W and lab speed v. -/
def velocity (W : ℝ) (v : Vec) : Form := Sum.elim (fun _ => W) (fun i => W * v i)

/-- The lowered four-velocity in this frame. -/
def lower (W : ℝ) (v : Vec) : Form := Sum.elim (fun _ => -W) (fun i => W * v i)

/-- Recover the lab fields from their two-form. -/
theorem components (E B : Vec) :
    Plasma.e (tensor E B) = E ∧ Plasma.b (tensor E B) = B := by
  refine ⟨rfl, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- Antisymmetry holds independently of conductivity. -/
theorem skew (E B : Vec) (i j : Idx) : tensor E B i j = -tensor E B j i := by
  fin_cases i <;> fin_cases j <;> simp [tensor]

/-- Ideal Ohm law for arbitrary motion and field. -/
theorem ideal (W : ℝ) (v B : Vec) :
    Plasma.force (tensor (B ⨯₃ v) B) (velocity W v) = 0 := by
  rw [Plasma.force_free_iff (skew _ _), (components _ _).1, (components _ _).2]
  constructor
  · simp [dotProduct, Fin.sum_univ_three, Plasma.spatial, velocity, space, cross_apply]
    ring
  · funext i
    fin_cases i <;> simp [Plasma.spatial, velocity, time, space, cross_apply] <;> ring

/-- Total stress from the perfect fluid and the Maxwell tensor. -/
def total (e p W : ℝ) (v E B : Vec) (i j : Idx) :=
  Fluid.perfect Fluid.eta (lower W v) e p i j + stress Fluid.eta Fluid.eta (tensor E B) i j

/-- Momentum density includes the electromagnetic Poynting momentum. -/
def momentum (e p W : ℝ) (v E B : Vec) (j : Fin 3) :=
  (e+p) * W^2 * v j + (E ⨯₃ B) j / (4*π)

/-- Spatial momentum flux including both magnetic and electric tension. -/
def flux (e p W : ℝ) (v E B : Vec) (i j : Fin 3) :=
  (e+p) * W^2 * v i * v j +
    (if i = j then p + (E ⬝ᵥ E + B ⬝ᵥ B) / (8*π) else 0) -
      (E i * E j + B i * B j) / (4*π)

private theorem four (f : Idx → ℝ) : ∑ i, f i =
    f time + (f (space 0) + f (space 1) + f (space 2)) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc, time, space]

/-- The Maxwell invariant in lab coordinates. -/
theorem square (E B : Vec) :
    invariant Fluid.eta (tensor E B) = 2 * (B ⬝ᵥ B - E ⬝ᵥ E) := by
  simp only [invariant, four]
  simp [raise, tensor, Fluid.eta, time, space, dotProduct, Fin.sum_univ_three]
  ring

/-- Mixed time-space row of the physical stress. -/
theorem momentum_eq (e p W : ℝ) (v E B : Vec) (j : Fin 3) :
    -total e p W v E B time (space j) = momentum e p W v E B j := by
  simp only [total, Fluid.perfect, stress, square, four]
  fin_cases j <;> simp [Fluid.eta, lower, tensor, time, space, momentum, cross_apply] <;> ring

/-- Every component of the spatial stress agrees with its lab flux. -/
theorem flux_eq (e p W : ℝ) (v E B : Vec) (i j : Fin 3) :
    total e p W v E B (space i) (space j) = flux e p W v E B i j := by
  simp only [total, Fluid.perfect, stress, square, four]
  fin_cases i <;> fin_cases j <;> simp [Fluid.eta, lower, tensor, time, space, flux,
    dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Faraday flux across a plane with normal n. It is the contraction
of the conservative induction flux in Plasma.induction_flux. -/
def induction (n v B : Vec) := fun j => (n ⬝ᵥ v) * B j - (n ⬝ᵥ B) * v j

/-- Explicit relation to the antisymmetric two-index flux. -/
theorem induction_eq (n v B : Vec) (j : Fin 3) :
    induction n v B j = ∑ i, n i * (v i * B j - v j * B i) := by
  simp [induction, dotProduct, Fin.sum_univ_three]
  ring


end PhyslibElectromagnetism.Curved.MHD
