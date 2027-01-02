/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Shock
public import PhyslibElectromagnetism.Curved.Adiabatic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination

/-!
# Perpendicular relativistic magnetofluid shocks

Consider a planar discontinuity at rest in an orthonormal frame. Flow
is normal (along x), with comoving field b along z. Use c = 1, unit
baryon mass, signature (−,+,+,+) and Gaussian electromagnetic units.
Derive the jump laws from weak baryon, Faraday and total stress balance.
The tangential magnetic field may jump, allowing a sheet current.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Shock
open Fluid Slice

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Y₂" => (Sum.inr 1 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

/-- Constant proper state with positive baryon density, positive pressure
and future unit four-velocity (w,u,0,0). The energy e includes rest mass. -/
structure State where
  n : ℝ
  e : ℝ
  p : ℝ
  b : ℝ
  w : ℝ
  u : ℝ
  density_pos : 0 < n
  pressure_pos : 0 < p
  future : 0 < w
  unit : w^2 = 1 + u^2

namespace State

variable (S : State)

/-- Contravariant four-velocity. -/
def velocity (i : Idx) : ℝ := if i = T₀ then S.w else if i = X₁ then S.u else 0

/-- Lowered four-velocity in the orthonormal shock frame. -/
def covelocity (i : Idx) : ℝ := if i = T₀ then -S.w else if i = X₁ then S.u else 0

/-- Ideal field with B_z = wb and E_y = ub in this frame. -/
def twoForm (i j : Idx) : ℝ :=
  let A (k : Idx) := if k = T₀ then -S.u*S.b else if k = X₁ then S.w*S.b else 0
  (if j = Y₂ then A i else 0) - (if i = Y₂ then A j else 0)

/-- Total covariant fluid plus Maxwell stress from the two constitutive laws. -/
def total (i j : Idx) :=
  perfect eta S.covelocity S.e S.p i j + stress eta eta S.twoForm i j

/-- Baryon current. -/
def baryons : Current := ⟨S.n*S.w, S.n*S.u⟩

/-- Faraday current for the z component of the magnetic field. -/
def induction : Current := ⟨S.twoForm X₁ Y₂, S.twoForm Y₂ T₀⟩

/-- Mixed stress component Tⁱⱼ as a current in t and x. -/
def stressCurrent (j : Idx) : Current := ⟨-S.total T₀ j, S.total X₁ j⟩

/-- Baryon flux in the shock frame. -/
def mass := S.n*S.u

/-- Thermal plus magnetic pressure. -/
def pressure := S.p + S.b^2/(8*Real.pi)

/-- Total enthalpy per baryon for perpendicular propagation. -/
def enthalpy := (S.e + S.p + S.b^2/(4*Real.pi)) / S.n

/-- Advected entropy variable of the gamma-law fluid in fixed units. -/
def specific (γ : ℝ) :=
  Magnetofluid.entropy γ (fun _ => S.p) (fun _ => S.n) 0

/-- Entropy carried by the baryon current. -/
def entropyCurrent (γ : ℝ) : Current :=
  ⟨S.n*S.w*S.specific γ, S.mass*S.specific γ⟩

private theorem four (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f X₁ + f Y₂ + f Z₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

/-- The orthonormal metric lowers velocity and its squared norm is −1. -/
theorem normalised :
    (∀ i, (∑ j, eta i j * S.velocity j) = S.covelocity i) ∧
    (∑ i, S.covelocity i * S.velocity i) = -1 := by
  constructor
  · intro i
    rw [four]
    fin_cases i <;> simp [eta, time, velocity, covelocity]
  · rw [four]
    simp [velocity, covelocity]
    nlinarith [S.unit]

/-- The ideal condition follows from the two-form, including the time equation. -/
theorem ideal : Plasma.force S.twoForm S.velocity = 0 := by
  funext i
  simp only [Plasma.force, four]
  fin_cases i <;> simp [velocity, twoForm]
  ring

/-- The invariant FᵢⱼFⁱʲ is twice the squared comoving field. -/
theorem square : invariant eta S.twoForm = 2*S.b^2 := by
  simp only [invariant, four]
  simp [raise, twoForm, eta, time]
  linear_combination 2*S.b^2*S.unit

/-- The flux of the complete stress tensor in each conservation equation.
For j = 0 this is minus the energy flux, since j is a lower index. -/
theorem stress_flux (j : Idx) :
    (S.stressCurrent j).normal 0 =
      if j = T₀ then -(S.mass*S.enthalpy*S.w)
      else if j = X₁ then S.mass*S.enthalpy*S.u + S.pressure else 0 := by
  have hn := S.density_pos.ne'
  have hp := Real.pi_ne_zero
  simp only [stressCurrent, Current.normal, zero_mul, sub_zero, total, perfect, stress,
    S.square, four]
  fin_cases j <;> simp [eta, time, twoForm, covelocity, mass, enthalpy, pressure] <;>
    field_simp <;> ring_nf
  rw [S.unit]
  ring

end State

variable {L R : State}

/-- Impose the three families of conservation laws weakly, before
simplifying the current components. -/
def balances (L R : State) : Prop :=
  weak 0 L.baryons R.baryons ∧ weak 0 L.induction R.induction ∧
  ∀ j, weak 0 (L.stressCurrent j) (R.stressCurrent j)

/-- Four scalar jump conditions are necessary and sufficient for all
the weak balances. There is no division by the normal velocity. -/
theorem balances_iff (L R : State) : balances L R ↔
    R.mass = L.mass ∧ R.u*R.b = L.u*L.b ∧
    R.mass*R.enthalpy*R.w = L.mass*L.enthalpy*L.w ∧
    R.mass*R.enthalpy*R.u + R.pressure = L.mass*L.enthalpy*L.u + L.pressure := by
  simp only [balances, weak_iff, State.stress_flux]
  simp only [State.baryons, State.induction, State.twoForm, Current.normal, zero_mul,
    sub_zero, ite_true, reduceCtorEq, ite_false, zero_sub, neg_mul, neg_neg]
  change R.mass = L.mass ∧ _ ∧ _ ↔ _
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨by simpa using h T₀, by simpa using h X₁⟩
  · rintro ⟨he, hp⟩ j
    fin_cases j <;> simp [he, hp]

/-- For nonzero mass flux the comoving magnetic field per baryon
and the energy per baryon are both transmitted unchanged. -/
theorem transmitted (h : balances L R) (hj : L.mass ≠ 0) :
    R.b/R.n = L.b/L.n ∧ R.enthalpy*R.w = L.enthalpy*L.w := by
  obtain ⟨hm, hb, he, _⟩ := (balances_iff L R).mp h
  constructor
  · apply mul_left_cancel₀ hj
    conv_lhs => rw [← hm]
    have hl := L.density_pos.ne'
    have hr := R.density_pos.ne'
    unfold State.mass
    field_simp
    exact hb
  · rw [hm, mul_assoc, mul_assoc] at he
    exact mul_left_cancel₀ hj he

/-- Relativistic Taub adiabat with total pressure and specific enthalpy.
It follows from the weak equations and the unit four-velocities. -/
theorem taub (h : balances L R) (hj : L.mass ≠ 0) :
    R.enthalpy^2 - L.enthalpy^2 = (R.pressure - L.pressure) *
      (R.enthalpy/R.n + L.enthalpy/L.n) := by
  obtain ⟨hm, _, _, hp⟩ := (balances_iff L R).mp h
  have he := congrArg (fun z : ℝ => z^2) (transmitted h hj).2
  rw [mul_pow, mul_pow, R.unit, L.unit] at he
  have ht (S : State) : S.mass * (S.enthalpy/S.n) = S.enthalpy*S.u := by
    have hn := S.density_pos.ne'
    unfold State.mass
    field_simp
  have hf : L.mass * (R.enthalpy/R.n + L.enthalpy/L.n) =
      R.enthalpy*R.u + L.enthalpy*L.u := by
    rw [mul_add, ht L]
    conv_lhs => lhs; rw [← hm, ht R]
  rw [hm] at hp
  rw [show R.pressure - L.pressure =
      L.mass * (L.enthalpy*L.u - R.enthalpy*R.u) by linarith only [hp],
    mul_comm L.mass, mul_assoc, hf]
  linarith only [he]

/-- Positive baryon flow from left to right turns nonnegative entropy
production into the downstream entropy condition. -/
theorem entropy_iff (h : balances L R) (hj : 0 < L.mass) (γ : ℝ) :
    production 0 (L.entropyCurrent γ) (R.entropyCurrent γ) ↔ L.specific γ ≤ R.specific γ := by
  rw [production_iff]
  simp only [Current.normal, State.entropyCurrent, zero_mul, sub_zero,
    ((balances_iff L R).mp h).1, mul_le_mul_iff_right₀ hj]

end PhyslibElectromagnetism.Curved.Shock
