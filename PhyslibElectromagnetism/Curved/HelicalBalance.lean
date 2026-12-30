/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonMode
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated angular momentum and Killing-energy flux

At each latitude the mismatch in the flux ratio is an exact
derivative. The correction is the alternating product of the two
quadratures of the vψ field and the ur density. At the poles a
regular mode has no boundary contribution. We make this endpoint
condition explicit and allow the angular chart itself to be singular.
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

variable {t ψ u : ℝ}

/-- A polar coordinate line of a horizon cross-section at fixed
advanced time t and azimuth ψ. -/
def sectionLine (t h ψ u : ℝ) : SpaceTime 3 :=
  (⟨Sum.elim (fun _ => t) ![h,0,ψ]⟩ : SpaceTime 3) + u • Lorentz.Vector.basis U₂

/-- Radius is constant on the line. -/
@[simp] theorem section_radius (t h ψ u : ℝ) : sectionLine t h ψ u R₁ = h := by
  simp [sectionLine,Lorentz.Vector.basis_apply]

/-- The polar coordinate on the line is precisely u. -/
@[simp] theorem section_latitude (t h ψ u : ℝ) : sectionLine t h ψ u U₂ = u := by
  simp [sectionLine,Lorentz.Vector.basis_apply]

private theorem section_diff {f : SpaceTime 3 → ℝ}
    (hd : DifferentiableAt ℝ f (sectionLine t h ψ u)) :
    HasDerivAt (fun y => f (sectionLine t h ψ y)) (∂_ U₂ f (sectionLine t h ψ u)) u := by
  have d : HasDerivAt (sectionLine t h ψ) (Lorentz.Vector.basis U₂) u := by
    unfold sectionLine
    simpa using ((hasDerivAt_id u).smul_const (Lorentz.Vector.basis U₂)).const_add
      (⟨Sum.elim (fun _ => t) ![h,0,ψ]⟩ : SpaceTime 3)
  exact hd.hasFDerivAt.comp_hasDerivAt u d

/-- The polar boundary correction in the two-quadrature identity. -/
def correction (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  density M a Q F x U₂ R₁ * G x V₀ P₃ - density M a Q G x U₂ R₁ * F x V₀ P₃

/-- The sum of the two real quadrature currents. This is twice
the phase-averaged stress current in the chosen normalisation. -/
def average (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (j : Idx) (x : SpaceTime 3) :=
  radial M a Q F x j + radial M a Q G x j

private theorem mismatch (M a Q ω : ℝ) (m : ℤ) (hs : ∀ i j, F x i j = -F x j i) :
    m * radial M a Q F x V₀ + ω * radial M a Q F x P₃ =
      contravariantPart M a Q ω m F x * F x V₀ P₃ -
      density M a Q F x U₂ R₁ * covariantPart ω m F x := by
  have hd : density M a Q F x U₂ R₁ = -density M a Q F x R₁ U₂ := by
    unfold density flux
    rw [raise_skew _ _ hs U₂ R₁,mul_neg]
  unfold covariantPart contravariantPart
  linear_combination ((m : ℝ) - ω) * flux_row M a Q hs 0 +
    ω * flux_row M a Q hs 1 + (m * F x V₀ U₂ + ω * F x P₃ U₂) * hd

/-- Both Maxwell equations together force an exact polar derivative.
This is the local origin of the integrated flux ratio m/ω. -/
theorem correction_derivative (hx : Ingoing.regular a (sectionLine t h ψ u))
    (p : Helical M a Q ω m F G (sectionLine t h ψ u)) :
    HasDerivAt (fun y => correction M a Q F G (sectionLine t h ψ y))
      (m * average M a Q F G V₀ (sectionLine t h ψ u) +
       ω * average M a Q F G P₃ (sectionLine t h ψ u)) u := by
  have f := p.1
  have g := p.2
  have a₁ := f.polar g.skew hx
  have a₂ := g.polar f.skew hx
  have d := ((section_diff (density_diff M Q hx f.diff U₂ R₁)).fun_mul
    (section_diff (g.diff V₀ P₃))).fun_sub
    ((section_diff (density_diff M Q hx g.diff U₂ R₁)).fun_mul (section_diff (f.diff V₀ P₃)))
  apply d.congr_deriv
  rw [a₁.1, a₁.2, a₂.1, a₂.2]
  unfold average
  linear_combination -mismatch M a Q ω m (f.skew _) - mismatch M a Q ω m (g.skew _)

/-- Latitude-integrated stress in a Killing direction for both
quadratures. Inward energy corresponds to j = v. -/
def integrated (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) (j : Idx) :=
  ∫ u in (-1 : ℝ)..1, average M a Q F G j (sectionLine t h ψ u)

/-- Hypotheses on the physical strip. Only the integrated flux
components need to be integrable. For the angular boundary term
we ask for a continuous extension with equal values at the poles. -/
structure RegularMode (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor)
    (t h ψ : ℝ) : Prop where
  mode : ∀ u ∈ Ioo (-1 : ℝ) 1, Helical M a Q ω m F G (sectionLine t h ψ u)
  energy : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t h ψ u)) volume (-1) 1
  angular : IntervalIntegrable
    (fun u => average M a Q F G P₃ (sectionLine t h ψ u)) volume (-1) 1
  poles : ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧ b 1 = b (-1) ∧
    ∀ u ∈ Ioo (-1 : ℝ) 1, b u = correction M a Q F G (sectionLine t h ψ u)

/-- The integrated energy and angular momentum currents are in the
ratio enforced by the helical frequency law. -/
theorem RegularMode.ratio (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) :
    m * integrated M a Q t h ψ F G V₀ + ω * integrated M a Q t h ψ F G P₃ = 0 := by
  obtain ⟨b,hb,he,hb'⟩ := p.poles
  unfold integrated
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (p.energy.const_mul _) (p.angular.const_mul _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hb _ ((p.energy.const_mul _).add (p.angular.const_mul _)),he,sub_self]
  intro u hu
  have hx : Ingoing.regular a (sectionLine t h ψ u) := by
    refine ⟨(scale_pos H (section_radius _ _ _ _)).ne',?_⟩
    rw [section_latitude]
    nlinarith [hu.1,hu.2]
  apply (correction_derivative hx (p.mode u hu)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  exact hb' v hv

end PhyslibElectromagnetism.Curved.Superradiance
