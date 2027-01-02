/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Magnetofluid
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Adiabatic evolution of a gamma-law ideal magnetofluid

Use signature (−,+,+,+), Gaussian charge and G = c = 1, with baryon
rest mass one. Assume baryon conservation independently of the Maxwell
action. The local equation of state is p = (γ−1)(e−n), where e includes
the baryon rest energy n. For positive n and p, the entropy variable is
log p − γ log n in fixed reference units, up to overall scale and offset.
Only smooth fluid regions are treated. No entropy condition at a shock
is inferred.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Magnetofluid
open GeneralRelativity SpaceTime Finset Filter Topology Gravity Plasma

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {u : SpaceTime 3 → Form}
  {e p n : SpaceTime 3 → ℝ} {γ : ℝ}

/-- Conservation of baryon number written as a coordinate divergence. -/
def continuity (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (n : SpaceTime 3 → ℝ) (x : SpaceTime 3) : Prop :=
  ∑ i, ∂_ i (fun y => weight C y * velocity C u y i * n y) x = 0

/-- In the comoving frame, expansion dilutes baryon number density. -/
theorem continuity_iff (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (dn : DifferentiableAt ℝ n x) :
    continuity C u n x ↔ along C u n x + n x * expansion C u x = 0 := by
  unfold continuity
  rw [transport h du dn, mul_eq_zero, or_iff_right h.positive.ne', add_comm, mul_comm]

private theorem along_eos (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
    (eos : ∀ᶠ y in 𝓝 x, p y = (γ - 1) * (e y - n y)) :
    along C u p x = (γ - 1) * (along C u e x - along C u n x) := by
  have he : p =ᶠ[𝓝 x] fun y => (γ - 1) * (e y - n y) := eos
  have ds : DifferentiableAt ℝ (fun y => e y - n y) x := de.sub dn
  unfold along
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [deriv_congr_nhds i he, deriv_const_mul_at i (γ - 1) ds, deriv_sub_at i de dn]; ring

/-- Pressure evolution follows from the two transport equations and the
equation of state. The proof requires no division by γ−1. -/
theorem pressure_evolution (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
    (eos : ∀ᶠ y in 𝓝 x, p y = (γ - 1) * (e y - n y))
    (hb : continuity C u n x) (he : energy C u e p x = 0) :
    along C u p x + γ * p x * expansion C u x = 0 := by
  have hc := (continuity_iff h du dn).mp hb
  unfold energy at he
  rw [along_eos C u de dn eos]
  linear_combination (γ - 1) * he - (γ - 1) * hc + expansion C u x * eos.self_of_nhds

/-- An entropy variable for a gamma-law gas in fixed reference units. -/
def entropy (γ : ℝ) (p n : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  Real.log (p x) - γ * Real.log (n x)

private theorem along_log (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    {f : SpaceTime 3 → ℝ} (df : DifferentiableAt ℝ f x) (hf : 0 < f x) :
    along C u (fun y => Real.log (f y)) x = (f x)⁻¹ * along C u f x := by
  unfold along
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [SpaceTime.deriv, fderiv.log df hf.ne', smul_apply, smul_eq_mul]
  ring

/-- Exact entropy advection for a smooth ideal gamma-law flow. -/
theorem adiabatic (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
    (eos : ∀ᶠ y in 𝓝 x, p y = (γ - 1) * (e y - n y))
    (hb : continuity C u n x) (he : energy C u e p x = 0)
    (hp : 0 < p x) (hn : 0 < n x) :
    along C u (entropy γ p n) x = 0 := by
  have dp : DifferentiableAt ℝ p x := ((de.sub dn).const_mul (γ - 1)).congr_of_eventuallyEq eos
  have ds : along C u (entropy γ p n) x =
      along C u (fun y => Real.log (p y)) x - γ * along C u (fun y => Real.log (n y)) x := by
    have dl : DifferentiableAt ℝ (fun y => γ * Real.log (n y)) x :=
      (dn.log hn.ne').const_mul _
    unfold along entropy
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      rw [deriv_sub_at i (dp.log hp.ne') dl, deriv_const_mul_at i γ (dn.log hn.ne')]; ring
  have pe := pressure_evolution h du de dn eos hb he
  have ne := (continuity_iff h du dn).mp hb
  rw [ds, along_log C u dp hp, along_log C u dn hn,
    eq_neg_of_add_eq_zero_left pe, eq_neg_of_add_eq_zero_left ne]
  field_simp
  ring

/-- For a gamma-law fluid coupled to the field by total conservation,
stationary Maxwell action and ideal conductivity imply an adiabatic flow,
including in a time-dependent spacetime. -/
theorem adiabatic_of_action {A J : SpaceTime 3 → Form} {U : Set (SpaceTime 3)}
    (h : Regular C x) (hr : RegularAction U (weight C) C.ginvComp (field A) J)
    (ha : stationary U (weight C) C.ginvComp (field A) J)
    (hx : x ∈ U) (hd : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hu : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1)
    (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
    (hi : force (field A x) (velocity C u x) = 0)
    (ht : conserved C (matter C u e p) (field A) x)
    (eos : ∀ᶠ y in 𝓝 x, p y = (γ - 1) * (e y - n y))
    (hb : continuity C u n x) (hp : 0 < p x) (hn : 0 < n x) :
    along C u (entropy γ p n) x = 0 := by
  have dp : DifferentiableAt ℝ p x := ((de.sub dn).const_mul (γ - 1)).congr_of_eventuallyEq eos
  have he := ((conserved_iff_dynamics h hr ha hx hd du hu de dp hi).mp ht).1
  exact adiabatic h du de dn eos hb he hp hn

end PhyslibElectromagnetism.Curved.Magnetofluid
