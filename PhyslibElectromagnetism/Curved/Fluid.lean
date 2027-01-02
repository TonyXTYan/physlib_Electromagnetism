/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Plasma
public import PhyslibElectromagnetism.Curved.Balance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ideal magnetofluid stress and energy exchange

The perfect-fluid constitutive law is an input. At one event in a
comoving orthonormal frame the ideal condition eliminates the electric
field. The stress then follows by contraction, including tension along
the magnetic field. In a general chart a separate balance theorem
couples the field and material currents in any cyclic coordinate.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fluid

open Slice Plasma
open SpaceTime hiding space time
open scoped SpaceTime

/-- Orthonormal metric and inverse in the comoving frame. -/
def eta (i j : Idx) : ℝ := if i = j then (if i = time then -1 else 1) else 0

/-- Rest four-velocity in that frame. -/
def rest (i : Idx) : ℝ := if i = time then 1 else 0

/-- Perfect fluid with total proper energy density e, pressure p and
covariant unit velocity components u. -/
def perfect (g : Tensor) (u : Form) (e p : ℝ) (i j : Idx) : ℝ :=
  (e + p) * u i * u j + p * g i j

/-- Magnetic four-vector components in the rest frame, in Gaussian units. -/
def magnetic (F : Tensor) : Form := Sum.elim (fun _ => 0) (b F)

/-- Squared magnetic strength in the fluid rest frame. -/
def strength (F : Tensor) : ℝ := ∑ i, b F i ^ 2

private theorem row_zero {F : Tensor} (hi : force F rest = 0) (i : Idx) :
    F i time = 0 := by
  simpa [force, rest, mul_ite] using congrFun hi i

private theorem canonical {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    (hi : force F rest = 0) (i j : Idx) :
    F i j = Sum.elim (fun _ => 0) (fun a =>
      Sum.elim (fun _ => 0) (fun c => if c = a+1 then b F (a+2)
        else if a = c+1 then -b F (c+2) else 0) j) i := by
  have hz (k : Idx) : F k k = 0 := by linarith [hs k k]
  rcases i with i | i
  · rw [Subsingleton.elim i 0]
    exact (hs time j).trans (by rw [row_zero hi, neg_zero]; rfl)
  rcases j with j | j
  · rw [Subsingleton.elim j 0]
    exact row_zero hi _
  fin_cases i <;> fin_cases j <;> first | rfl | exact hz _ | exact hs _ _

private theorem contraction {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    (hi : force F rest = 0) (i j : Idx) :
    (∑ a, ∑ c, F i a * eta a c * F j c) =
      strength F * (eta i j + rest i * rest j) - magnetic F i * magnetic F j := by
  simp only [eta, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    strength, magnetic, rest]
  simp only [canonical hs hi]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [time, Fin.reduceFinMk] <;> ring

private theorem field_square {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    (hi : force F rest = 0) : invariant eta F = 2 * strength F := by
  have h : invariant eta F =
      ∑ i, ∑ k, eta i k * (∑ j, ∑ l, F i j * eta j l * F k l) := by
    simp only [invariant, raise, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [h]
  simp only [contraction hs hi]
  simp only [eta, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, time, rest, magnetic, strength]
  ring

/-- Ideal relativistic MHD stress in an orthonormal comoving frame,
for an antisymmetric field obeying perfect conductivity. The material
pressure acquires B²/(8π), the enthalpy density acquires B²/(4π), and
the field contributes a directional tension. No equation of state is used. -/
theorem ideal_stress (e p : ℝ) {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    (hi : force F rest = 0) (i j : Idx) :
    perfect eta (-rest) e p i j + stress eta eta F i j =
      (e + p + strength F / (4 * Real.pi)) * rest i * rest j +
      (p + strength F / (8 * Real.pi)) * eta i j -
      magnetic F i * magnetic F j / (4 * Real.pi) := by
  rw [stress, contraction hs hi, field_square hs hi]
  simp only [perfect, Pi.neg_apply]
  ring

/-- Perfect conductivity precludes Joule heating in the fluid frame,
even if the fluid is accelerated by a nonzero Lorentz force. -/
theorem no_heating {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    {u : Form} (hi : force F u = 0) (J : Form) :
    ∑ i, u i * force F J i = 0 := by
  have hh : ∑ i, u i * force F J i = -∑ j, J j * force F u j := by
    simp only [force, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hs i j]; ring
  simp [hh, hi]

/-- In a cyclic coordinate j, local conservation of combined stress is
equivalent to the Lorentz force law for the material stress density L.
Here Lⁱⱼ = 4π w Tⁱⱼ(matter). Stationarity supplies the field equation.
No constitutive restriction on the material is needed for this exchange. -/
theorem exchange {U : Set (SpaceTime 3)} {w : SpaceTime 3 → ℝ}
    {gi L : SpaceTime 3 → Tensor} {A J : SpaceTime 3 → Form} {x : SpaceTime 3}
    (h : RegularAction U w gi (field A) J) (ha : stationary U w gi (field A) J)
    (hx : x ∈ U) (hd : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x)
    (j : Idx) (dw : DifferentiableAt ℝ w x) (hw : ∂_ j w x = 0)
    (dg : ∀ a b, DifferentiableAt ℝ (fun y => gi y a b) x)
    (hg : ∀ a b, ∂_ j (fun y => gi y a b) x = 0) :
    let F := field A
    let H := flux w gi F
    divergence L x j + divergence (fun y => mixed (H y) (F y)) x j = 0 ↔
      divergence L x j = 4 * Real.pi * w x * force (F x) (J x) j := by
  have df (a b : Idx) : DifferentiableAt ℝ (fun y => field A y a b) x :=
    (deriv_differentiableAt a (hd b)).sub (deriv_differentiableAt b (hd a))
  dsimp only
  rw [balance_of_action h ha hx hd j, cyclic_work j (h.symm x) df dg dw hw hg]
  simp only [force, neg_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero]

end PhyslibElectromagnetism.Curved.Fluid
