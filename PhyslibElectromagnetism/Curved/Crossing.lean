/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SignedCharts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pullbacks to the bifurcation chart

A direct Jacobian calculation identifies the metric on both signed
copies. The gauge shift is d(Qh log |V|/(h−M)). Only the regular
gauge and metric are used on V = 0. These equalities do not require
Boyer–Lindquist coordinates or division by Δ.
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

/-- Matrix of the coordinate change, advanced index first. -/
def differential (d a H U V : ℝ) (i j : Idx) :=
  if i = V₀ then if j = V₀ then H/d * V⁻¹ else 0
  else if i = U₁ then if j = V₀ then U else if j = U₁ then V else 0
  else if i = Z₂ then if j = Z₂ then 1 else 0
  else if j = V₀ then a/d * V⁻¹ else if j = P₃ then 1 else 0

private theorem dlog (C : ℝ) (hv : x V₀ ≠ 0) (j : Idx) :
    ∂_ j (fun z : SpaceTime 3 => C * Real.log (z V₀)) x =
      C * (x V₀)⁻¹ * (if j = V₀ then 1 else 0) :=
  deriv_comp_coord (fun s => C * Real.log s) _ V₀ x
    ((Real.hasDerivAt_log hv).const_mul C) j

/-- Entries of the differential are actual derivatives. -/
theorem jacobian (M a h : ℝ) (hv : x V₀ ≠ 0) (i j : Idx) :
    ∂_ j (fun z => advanced M a h z i) x =
      differential (h-M) a (h^2+a^2) (x U₁) (x V₀) i j := by
  have hv' := differentiableAt_coord V₀ x
  have hu := differentiableAt_coord U₁ x
  have hm : DifferentiableAt ℝ (fun z : SpaceTime 3 => z U₁ * z V₀) x := hu.mul hv'
  have hc : DifferentiableAt ℝ (fun _ : SpaceTime 3 => h) x := differentiableAt_const _
  have hl : DifferentiableAt ℝ (fun z : SpaceTime 3 => a/(h-M)*Real.log (z V₀)) x :=
    ((log_analytic hv).differentiableAt.const_mul _)
  fin_cases i <;> simp [advanced, radius, offset, differential, deriv_const_at,
    deriv_add_at j hc hm, deriv_mul_at j hu hv',
    deriv_add_at j (differentiableAt_coord P₃ x) hl, deriv_apply_self, dlog _ hv] <;>
    fin_cases j <;> simp

set_option maxHeartbeats 3000000 in
private theorem transformed {d a S B L Y U V : ℝ} (hd : d ≠ 0) (hs : S ≠ 0)
    (hv : V ≠ 0) (he : B = S + a^2*Y) :
    let D := U*V*(U*V+2*d)
    pull (differential d a (B-U*V*L) U V)
      (frame ((a^2*Y-D)/S) 1 (-a*Y*(B-D)/S) 0 (-a*Y) (S/Y) (Y*(B^2-a^2*D*Y)/S)) =
    coefficients d a S B L Y U V := by
  intro D
  funext i j
  simp only [pull, sum4]
  simp [differential, frame]
  fin_cases i <;> fin_cases j <;> simp [coefficients, frame, D] <;> field_simp
  all_goals rw [he]
  all_goals ring

/-- On the common domain the new tensor pulls back the advanced chart. -/
theorem pull_metric (H : Simple M a Q h) (hx : valid a h x) (hv : x V₀ ≠ 0) :
    pull (fun i j => ∂_ j (fun z => advanced M a h z i) x)
      (Ingoing.metric M a Q (advanced M a h x)) = bridge M a h x := by
  have hB : radius h x ^ 2 + a^2 = scale a h x + a^2 * (1 - x Z₂ ^ 2) := by
    unfold scale sigma
    ring
  have ht := transformed (U := x U₁) (L := radius h x+h) H.slope hx.1 hv hB
  have e : radius h x ^ 2 + a^2 - x U₁*x V₀*(radius h x+h) = h^2+a^2 := by
    unfold radius offset
    ring
  rw [e] at ht
  simp only [jacobian M a h hv, Ingoing.metric, bridge]
  have hr : advanced M a h x U₁ = radius h x := by simp [advanced]
  have hu : advanced M a h x Z₂ = x Z₂ := by simp [advanced]
  unfold weight
  rw [hr, hu, factor H]
  exact ht

/-- The singular piece of the advanced potential is removed by an
exact form. The resulting potential is regular at both branches. -/
theorem pull_potential (H : Simple M a Q h) (hx : valid a h x) (hv : x V₀ ≠ 0) (j : Idx) :
    (∑ i, (∂_ j (fun z => advanced M a h z i) x) * potential a Q (advanced M a h x) i) +
      (∂_ j (fun z : SpaceTime 3 => Q*h/(h-M)*Real.log (z V₀)) x) =
    gaugeField M a Q h x j := by
  have hd := H.slope
  have hs := hx.1
  unfold scale at hs
  simp only [jacobian M a h hv, dlog _ hv, sum4]
  fin_cases j <;> simp [advanced, potential, timePart, phiPart, differential, gaugeField, scale] <;>
    field_simp
  unfold sigma radius offset
  ring

end PhyslibElectromagnetism.Curved.Kruskal
