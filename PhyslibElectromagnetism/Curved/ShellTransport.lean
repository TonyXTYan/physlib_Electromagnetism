/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.HelicalCurrent
public import PhyslibElectromagnetism.Curved.Superradiance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Flux conservation from the rotating horizon to exterior spheres

Work on each finite radial shell. The two-variable integrability
condition below is imposed only on the radial derivative of the
energy current. Polar sections may be singular at the endpoints
provided their boundary flux cancels. Fubini and the fundamental
theorem of calculus then propagate the net power to every sphere.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Superradiance
open SpaceTime Set Filter Rotating
open Ingoing (frame sum4)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h ω : ℝ} {m : ℤ} {F G : SpaceTime 3 → Tensor} {x : SpaceTime 3}

open MeasureTheory

variable {t ψ R u r : ℝ}

/-- Radial derivative of the stationary energy current. -/
def transportDensity (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ r u : ℝ) : ℝ :=
  ∂_ R₁ (fun y => current M a Q F G y R₁ V₀) (sectionLine t r ψ u)

/-- Regularity and physical boundary conditions for an exterior shell.
The inner endpoint may be the future horizon. -/
structure Shell (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor)
    (t ψ h R : ℝ) : Prop where
  positive : 0 < h
  order : h ≤ R
  mode : ∀ r ∈ Ioo h R, ∀ u ∈ Ioo (-1 : ℝ) 1, Helical M a Q ω m F G (sectionLine t r ψ u)
  faces : ∀ u ∈ Ioo (-1 : ℝ) 1, ContinuousOn
    (fun r => average M a Q F G V₀ (sectionLine t r ψ u)) (Icc h R)
  outer : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t R ψ u)) volume (-1) 1
  inner : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t h ψ u)) volume (-1) 1
  poles : ∀ r ∈ Ioo h R, ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧ b 1 = b (-1) ∧
    ∀ u ∈ Ioo (-1 : ℝ) 1, b u = -current M a Q F G (sectionLine t r ψ u) U₂ V₀
  integrable : Integrable (Function.uncurry (transportDensity M a Q F G t ψ))
    ((volume.restrict (Ioo h R)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))

private theorem regular (p : Shell M a Q ω m F G t ψ h R)
    (hr : r ∈ Ioo h R) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    Ingoing.regular a (sectionLine t r ψ u) := by
  have : 0 < r := p.positive.trans hr.1
  constructor
  · rw [weight,sigma,section_radius]
    positivity
  · rw [section_latitude]
    nlinarith [hu.1,hu.2]

private theorem radial_line (t ψ u r : ℝ) :
    HasDerivAt (fun y => sectionLine t y ψ u) (Lorentz.Vector.basis R₁) r := by
  have e : (fun y => sectionLine t y ψ u) =
      fun y => sectionLine t 0 ψ u + y • Lorentz.Vector.basis R₁ := by
    funext y
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [sectionLine,Lorentz.Vector.basis_apply]
  rw [e]
  simpa using ((hasDerivAt_id r).smul_const (Lorentz.Vector.basis R₁)).const_add
    (sectionLine t 0 ψ u)

/-- Derivative along a polar line agrees with that along a radial line
after changing from the radial to the negative polar current. -/
theorem Shell.polar (p : Shell M a Q ω m F G t ψ h R)
    (hr : r ∈ Ioo h R) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => -current M a Q F G (sectionLine t r ψ y) U₂ V₀)
      (transportDensity M a Q F G t ψ r u) u := by
  have hx := regular p hr hu
  have q := p.mode r hr u hu
  have dl : HasDerivAt (sectionLine t r ψ) (Lorentz.Vector.basis U₂) u := by
    unfold sectionLine
    simpa using ((hasDerivAt_id u).smul_const (Lorentz.Vector.basis U₂)).const_add
      (⟨Sum.elim (fun _ => t) ![r,0,ψ]⟩ : SpaceTime 3)
  unfold transportDensity
  rw [eq_neg_of_add_eq_zero_left (q.transport hx)]
  exact ((q.current_diff hx U₂ V₀).hasFDerivAt.comp_hasDerivAt u dl).neg

private theorem open_ftc {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hi : IntegrableOn g (Ioo a b)) : (∫ x in Ioo a b, g x) = f b - f a := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hi)

/-- The radial flux has constant latitude integral. This is the
conservation step from the field equations to the two ends. -/
theorem Shell.conservation (p : Shell M a Q ω m F G t ψ h R) :
    integrated M a Q t R ψ F G V₀ = integrated M a Q t h ψ F G V₀ := by
  let D := transportDensity M a Q F G t ψ
  let J (r u : ℝ) := average M a Q F G V₀ (sectionLine t r ψ u)
  have ha : (-1 : ℝ) ≤ 1 := by norm_num
  have h₁ : (∫ r in Ioo h R, ∫ u in Ioo (-1 : ℝ) 1, D r u) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,p.integrable.prod_right_ae] with r hr hi
    obtain ⟨b,hb,he,hb'⟩ := p.poles r hr
    change (∫ u in Ioo (-1 : ℝ) 1, D r u) = 0
    rw [open_ftc (g := D r) ha hb _ hi,he,sub_self]
    intro u hu
    apply (p.polar hr hu).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact hb' v hv
  have h₂ : (∫ u in Ioo (-1 : ℝ) 1, ∫ r in Ioo h R, D r u) =
      ∫ u in Ioo (-1 : ℝ) 1, J R u - J h u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,p.integrable.prod_left_ae] with u hu hi
    apply open_ftc p.order (p.faces u hu) _ hi
    intro r hr
    exact ((p.mode r hr u hu).current_diff (regular p hr hu) R₁ V₀).hasFDerivAt.comp_hasDerivAt
      r (radial_line t ψ u r)
  rw [integral_integral_swap p.integrable,h₂] at h₁
  apply sub_eq_zero.mp
  unfold integrated
  rw [← intervalIntegral.integral_sub p.outer p.inner,intervalIntegral.integral_of_le ha,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h₁

/-- The sign of the net energy flux on any exterior sphere is
therefore fixed by the horizon detuning. -/
theorem Shell.extraction_iff (p : Shell M a Q ω m F G t ψ h R)
    (q : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (hw : 0 < ω)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hf : transverse M a Q t h ψ F G u ≠ 0) :
    integrated M a Q t R ψ F G V₀ < 0 ↔ ω < m * spin a h := by
  rw [p.conservation]
  exact q.extraction_iff H hw hu hf


end PhyslibElectromagnetism.Curved.Superradiance
