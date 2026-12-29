/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Ingoing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Kerr–Newman connection in the advanced chart

Differentiate the regular metric, then differentiate the resulting
Levi-Civita coefficients. All reciprocal jets have denominators Σ or
1−u². The zero-mass reference domain is used only to justify those
derivatives. The metric, connection and curvature retain the physical M.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Ingoing
open SpaceTime GeneralRelativity Rotating
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}


open Jet

/-- The physical horizon polynomial on the reference jet domain. -/
def radial (M : ℝ) : Jet 0 a Q :=
  B - C (2*M) * Jet.coord R₁ + C (Q^2)

/-- Value of the horizon jet, including the physical mass. -/
@[simp] theorem radial_val (z : SpaceTime 3) :
    (radial M : Jet 0 a Q).val z = delta M a Q (z R₁) := by
  simp [radial, C, Jet.coord, delta]

/-- Partial derivatives of the horizon polynomial. -/
@[simp] theorem radial_slope (i : Idx) (z : SpaceTime 3) :
    (radial M : Jet 0 a Q).slope i z = (if i = R₁ then 2 * (z R₁ - M) else 0) := by
  by_cases h : i = R₁ <;> simp [radial, C, Jet.coord, h, mul_sub]

private def gJet (M a Q : ℝ) (i j : Idx) : Jet 0 a Q :=
  let D : Jet 0 a Q := radial M
  frame ((C (a^2)*Y-D)*s) (C 1) (C (-a)*Y*(B-D)*s) 0 (C (-a)*Y) (S*y)
    (Y*(B*B-C (a^2)*D*Y)*s) i j

private theorem gJet_eq (M a Q : ℝ) (i j : Idx) :
    (gJet M a Q i j).val = fun z => metric M a Q z i j := by
  funext z
  fin_cases i <;> fin_cases j <;> simp [gJet, metric, frame, C, div_eq_mul_inv, ← pow_two]

/-- Levi-Civita coefficients in advanced coordinates, grouped by the
symmetric pair of lower indices. The radial-radial terms all vanish. -/
def connection (M a Q : ℝ) (k i j : Idx) : Jet 0 a Q :=
  let r : Jet 0 a Q := Jet.coord R₁
  let u : Jet 0 a Q := Jet.coord U₂
  let D : Jet 0 a Q := radial M
  let w := B - D
  let H := r*w - C M*S
  let V := C (a^2)*u*w*s*s
  let Z := if k = V₀ then B else if k = R₁ then D else C a
  if i = V₀ ∧ j = V₀ then
    if k = U₂ then Y*V*s else Z*H*s*s*s
  else if (i = R₁ ∧ j = V₀) ∨ (j = R₁ ∧ i = V₀) then
    if k = R₁ then -H*s*s else 0
  else if (i = U₂ ∧ j = V₀) ∨ (j = U₂ ∧ i = V₀) then
    if k = V₀ then V else if k = P₃ then C a*u*w*s*s*y else 0
  else if (i = V₀ ∧ j = P₃) ∨ (j = V₀ ∧ i = P₃) then
    if k = U₂ then C (-a)*Y*u*w*B*s*s*s else C (-a)*Y*Z*H*s*s*s
  else if (i = R₁ ∧ j = U₂) ∨ (j = R₁ ∧ i = U₂) then
    if k = U₂ then r*s else if k = P₃ then C a*u*s*y else C (a^2)*u*s
  else if (i = R₁ ∧ j = P₃) ∨ (j = R₁ ∧ i = P₃) then
    if k = V₀ then C a*Y*r*s else if k = R₁ then C a*Y*(H+S*r)*s*s
    else if k = U₂ then C (-a)*Y*u*s else r*s
  else if i = U₂ ∧ j = U₂ then
    if k = U₂ then u*B*s*y else -Z*r*s*y
  else if (i = U₂ ∧ j = P₃) ∨ (j = U₂ ∧ i = P₃) then
    if k = V₀ then C (-a)*Y*V else if k = P₃ then -u*y - V else 0
  else if i = P₃ ∧ j = P₃ then
    if k = U₂ then Y*u*(B*B*B-C (a^2)*Y*D*(B+S))*s*s*s
    else Z*Y*(C (a^2)*Y*H-r*S*S)*s*s*s
  else 0

set_option maxHeartbeats 20000000 in
private theorem gamma_values (hx : regular a x) (k i j : Idx) :
    (1 / 2 : ℝ) * (∑ l, inverse M a Q x k l *
      ((gJet M a Q j l).slope i x + (gJet M a Q i l).slope j x -
        (gJet M a Q i j).slope l x)) = (connection M a Q k i j).val x := by
  obtain ⟨hS, hY⟩ := hx
  rw [sum4]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [inverse, frame, gJet, connection, C, Jet.coord, radius_identity] <;>
    field_simp <;> ring

/-- All 64 entries of the connection table follow from the metric. -/
theorem christoffel (hx : regular a x) (k i j : Idx) :
    (chart M a Q).christoffel x k i j = (connection M a Q k i j).val x := by
  have dg (i j k : Idx) :
      ∂_ i (fun z => metric M a Q z j k) x = (gJet M a Q j k).slope i x := by
    rw [← gJet_eq, Jet.correct _ (reference hx Q)]
  simp only [CoordinateMetric.christoffel, chart_g, chart_gi, dg]
  exact gamma_values hx k i j

end PhyslibElectromagnetism.Curved.Ingoing
