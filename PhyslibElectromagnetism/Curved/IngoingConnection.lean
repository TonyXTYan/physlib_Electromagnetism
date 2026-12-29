/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.IngoingGamma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Ricci and Einstein tensors through the Kerr–Newman horizons

Differentiate the connection on the entire open advanced patch. In
particular, no cancellation with a pole in Δ or continuity across a
missing point is needed to obtain the values at the horizons.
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

private theorem derivative_gamma (hx : regular a x) (l k i j : Idx) :
    ∂_ l (fun z => (chart M a Q).christoffel z k i j) x =
      (connection M a Q k i j).slope l x := by
  exact (deriv_congr_nhds l ((nearby hx).mono fun z hz =>
    christoffel (M := M) (Q := Q) hz k i j)).trans ((connection M a Q k i j).correct (reference hx Q) l)

private def contraction (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  let G := connection M a Q
  ∑ k, ((G k j i).slope k x - (G k k i).slope j x +
    ∑ l, ((G k k l).val x * (G l j i).val x - (G k j l).val x * (G l k i).val x))

private theorem charge (M a Q : ℝ) (x : SpaceTime 3) :
    Q^2 = delta M a Q (x R₁) - (x R₁ ^ 2 + a^2) + 2*M*x R₁ := by
  unfold delta
  ring

-- Each component is a rational identity. Eliminate Q² in favour of Δ
-- to keep the horizon factors intact until denominators have cancelled.
set_option maxHeartbeats 40000000 in
private theorem contract_eq (hx : regular a x) (i j : Idx) :
    contraction M a Q x i j = source M a Q x i j := by
  obtain ⟨hS, hY⟩ := hx
  simp only [contraction, sum4]
  fin_cases i <;> fin_cases j <;> simp [connection, C, Jet.coord, source, frame]
  all_goals try rw [charge M a Q x]
  all_goals field_simp
  all_goals unfold weight sigma
  all_goals ring

/-- Ricci curvature computed from the metric in Physlib's Riemann convention.
The off-diagonal vψ and rψ components are retained. -/
theorem ricci (hx : regular a x) (i j : Idx) :
    (chart M a Q).ricciComp x i j = source M a Q x i j := by
  rw [← contract_eq hx i j]
  simp only [CoordinateMetric.ricciComp, CoordinateMetric.riemannComp, derivative_gamma hx,
    christoffel hx, contraction]

set_option maxHeartbeats 1000000 in
/-- The scalar curvature vanishes, including for nonzero charge and spin. -/
theorem scalar_zero (hx : regular a x) : (chart M a Q).ricciScalar x = 0 := by
  simp only [CoordinateMetric.ricciScalar, chart_gi, ricci hx, sum4]
  obtain ⟨hs, hy⟩ := hx
  simp [inverse, source, frame, radius_identity]
  field_simp
  ring

/-- Einstein tensor of the advanced metric, also valid at Δ = 0. -/
theorem einstein_eq_source (hx : regular a x) (i j : Idx) :
    (chart M a Q).einsteinComp x i j = source M a Q x i j := by
  rw [CoordinateMetric.einsteinComp, scalar_zero hx, mul_zero, zero_mul, sub_zero, ricci hx]

end PhyslibElectromagnetism.Curved.Ingoing
