/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ExtremeShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agreement of the two extremal regular gauges

The second time coordinate is the negative retarded time. Reversing
both cyclic coordinates turns the retarded metric into the advanced
one with negative electromagnetic charge parameter. The two charts
therefore inherit the existing Einstein–Maxwell theorem separately.
Here we check that they represent the same metric and field.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

namespace Extremal
open Real

/-- Exact partial derivatives of a time or angular reversal. -/
private theorem diff {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d (x U₁)) (i j : Idx) :
    ∂_ j (fun z : SpaceTime 3 => 2*f (z U₁) - z i) x =
    2*d*(if j = U₁ then 1 else 0) - (if j = i then 1 else 0) := by
  have ht : HasDerivAt (fun r => 2*f r) (2*d) (x U₁) := hd.const_mul 2
  have hf : DifferentiableAt ℝ (fun z : SpaceTime 3 => 2*f (z U₁)) x :=
    (hd.differentiableAt.comp x (differentiableAt_coord U₁ x)).const_mul 2
  rw [deriv_sub_at j hf (differentiableAt_coord i x),
    deriv_comp_coord _ _ U₁ x ht j]
  simp [deriv_apply_self,eq_comm]

/-- The extremal overlap matrix is the derivative of reflect. -/
theorem jacobian (he : M^2 = a^2+Q^2) (hn : x U₁ ≠ M) (i j : Idx) :
    ∂_ j (fun z => reflect M a z i) x = jac M a Q (x U₁) i j := by
  obtain ⟨ht,hp,_⟩ := slopes he hn
  fin_cases i <;> simp [reflect, principal, jac, diff ht, diff hp, deriv_apply_self] <;>
    fin_cases j <;> simp <;> ring

/-- Both advanced charts have the same regular domain on the overlap. -/
theorem domain (M : ℝ) (hx : Ingoing.regular a x) :
    Ingoing.regular a (reflect M a x) := by
  simpa [Ingoing.regular, weight, reflect, principal] using hx

set_option maxHeartbeats 1800000 in
private theorem algebra {D B S Y a : ℝ} (hd : D ≠ 0) (hs : S ≠ 0)
    (he : B = S + a^2*Y) {J : Tensor}
    (hj : ∀ i j, J i j = if i = V₀ then if j = V₀ then (-1 : ℝ)
      else if j = U₁ then 2*B/D else 0
      else if i = P₃ then if j = P₃ then -1 else if j = U₁ then 2*a/D else 0
      else if i = j then 1 else 0) :
    let g := frame ((a^2*Y-D)/S) 1 (-a*Y*(B-D)/S) 0 (-a*Y) (S/Y) (Y*(B^2-a^2*D*Y)/S)
    pull J g = g := by
  dsimp only
  subst B
  funext i j
  simp only [pull,sum4,hj]
  fin_cases i <;> fin_cases j <;> simp [frame] <;> field_simp <;> ring

/-- Tensor compatibility on both connected components away from M. -/
theorem metric (he : M^2 = a^2+Q^2) (hn : x U₁ ≠ M) (hx : Ingoing.regular a x) :
    pull (jac M a Q (x U₁)) (Ingoing.metric M a (-Q) (reflect M a x)) =
      Ingoing.metric M a Q x := by
  have hd : delta M a Q (x U₁) ≠ 0 := by rw [square he]; exact pow_ne_zero _ (sub_ne_zero.mpr hn)
  have hr : Ingoing.metric M a (-Q) (reflect M a x) = Ingoing.metric M a Q x := by
    simp [Ingoing.metric,reflect,principal,weight,delta]
  rw [hr]
  exact algebra hd hx.1 (Ingoing.radius_identity a x) (fun _ _ => rfl)

/-- Exact gauge difference across the overlap. -/
theorem gauge (he : M^2 = a^2+Q^2) (hn : x U₁ ≠ M) (hx : Ingoing.regular a x) (j : Idx) :
    (∑ i, jac M a Q (x U₁) i j * potential a (-Q) (reflect M a x) i) =
      potential a Q x j + ∂_ j (fun z : SpaceTime 3 => starGauge M Q (z U₁)) x := by
  have hd : delta M a Q (x U₁) ≠ 0 := by rw [square he]; exact pow_ne_zero _ (sub_ne_zero.mpr hn)
  have hs := hx.1
  rw [sum4,deriv_comp_coord _ _ U₁ x (slopes he hn).2.2 j]
  unfold weight at hs
  fin_cases j <;> simp [jac,potential,timePart,phiPart,reflect,principal]
  all_goals field_simp
  unfold sigma
  ring

set_option maxHeartbeats 1200000 in
/-- Direct two-form agreement. -/
theorem faraday (M Q : ℝ) (hx : Ingoing.regular a x) :
    pull (jac M a Q (x U₁)) (field (potential a (-Q)) (reflect M a x)) =
      field (potential a Q) x := by
  rw [Rotating.field_eq _ (domain M hx).1, Rotating.field_eq _ hx.1]
  funext i j
  simp only [pull,sum4]
  fin_cases i <;> fin_cases j <;>
    simp [jac, reflect, principal, Rotating.mixed, Rotating.entries, electric, magnetic] <;> ring

end Extremal

end PhyslibElectromagnetism.Curved.Kruskal
