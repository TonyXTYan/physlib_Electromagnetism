/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Ingoing
public import PhyslibElectromagnetism.Curved.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Electromagnetic flux on a rotating Kerr–Newman horizon

Use the regular advanced chart (v,r,u,ψ), u = cos θ. Work in
G = c = 1 and Gaussian units, with all flux densities multiplied by
4π. Positive stationary energy is into the hole. The angular momentum
flux into the hole is minus the ψ component. At Δ = 0 the generator
χ = ∂ᵥ + Ω ∂ψ is normal to the horizon. Its flux is nonnegative for
every electromagnetic field, including superradiant modes.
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

/-- Signed angular velocity of a horizon at radius h. -/
def spin (a h : ℝ) := a / (h^2+a^2)

/-- A nonzero horizon radius. The argument works for either simple
root and also for a double root in the advanced chart. -/
structure Horizon (M a Q h : ℝ) : Prop where
  root : delta M a Q h = 0
  nonzero : h ≠ 0

/-- The contravariant electromagnetic field density in advanced coordinates. -/
def density (M a Q : ℝ) (F : SpaceTime 3 → Tensor) :=
  flux (weight a) (Ingoing.inverse M a Q) F

/-- Mixed radial stress density with the Gaussian factor removed. -/
def radial (M a Q : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) :=
  mixed (density M a Q F x) (F x) R₁ j

/-- The radial current is computed from the Maxwell stress obtained
by metric variation. -/
theorem radial_stress (M Q : ℝ) (F : SpaceTime 3 → Tensor)
    (hx : Ingoing.regular a x) (j : Idx) :
    radial M a Q F x j = 4 * Real.pi * weight a x *
      ∑ i, Ingoing.inverse M a Q x R₁ i *
        stress (Ingoing.metric M a Q x) (Ingoing.inverse M a Q x) (F x) i j := by
  apply mixed_stress _ _ _ _ _ _ (fun i j => (Ingoing.symmetry M a Q x i j).2)
  intro i j
  simp only [eq_comm (a := i) (b := j)]
  rw [← Ingoing.product M Q hx j i]
  apply Finset.sum_congr rfl
  intro k _
  rw [(Ingoing.symmetry M a Q x i k).2,(Ingoing.symmetry M a Q x k j).1,mul_comm]

/-- Generator energy per unit coordinate area, scaled by 4π. -/
def generatorFlux (M a Q h : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  radial M a Q F x V₀ + spin a h * radial M a Q F x P₃

/-- The physical horizon scale is positive. -/
theorem scale_pos (H : Horizon M a Q h) (hr : x R₁ = h) : 0 < weight a x := by
  rw [weight, sigma,hr]
  have := H.nonzero
  positivity

private theorem self_neg {t : ℝ} (e : t = -t) : t = 0 := by linarith

/-- Mixed flux for an arbitrary linear combination of the two symmetries. -/
theorem flux_row (M a Q : ℝ)
    (hF : ∀ i j, F x i j = -F x j i) (b : ℝ) :
    radial M a Q F x V₀ + b*radial M a Q F x P₃ =
      density M a Q F x R₁ U₂ * (F x V₀ U₂ + b*F x P₃ U₂) +
      (density M a Q F x R₁ P₃ - b*density M a Q F x R₁ V₀)*F x V₀ P₃ := by
  have hg : density M a Q F x R₁ R₁ = 0 := by
    unfold density flux
    have e := raise_skew (Ingoing.inverse M a Q x) (F x) hF R₁ R₁
    rw [show raise _ _ R₁ R₁ = 0 from (self_neg e),mul_zero]
  have a₁ := self_neg (hF V₀ V₀)
  have a₂ := self_neg (hF P₃ P₃)
  simp only [radial,mixed,sum4,hg,a₁,a₂,hF P₃ V₀]
  simp
  ring

private theorem density_components (H : Horizon M a Q h) (hr : x R₁ = h)
    (hy : 0 < 1-x U₂ ^ 2) (hF : ∀ i j, F x i j = -F x j i) :
    density M a Q F x R₁ U₂ =
      (1-x U₂ ^ 2)/weight a x * ((h^2+a^2)*F x V₀ U₂+a*F x P₃ U₂) ∧
    density M a Q F x R₁ P₃ - spin a h * density M a Q F x R₁ V₀ =
      weight a x / ((h^2+a^2)*(1-x U₂ ^ 2)) * F x V₀ P₃ := by
  have hs := (scale_pos H hr).ne'
  have hb : h^2+a^2 ≠ 0 := by have := H.nonzero; positivity
  have he := Ingoing.radius_identity a x
  rw [hr] at he
  have a₁ := self_neg (hF V₀ V₀)
  have a₂ := self_neg (hF P₃ P₃)
  simp only [density,flux,raise,Ingoing.inverse,sum4]
  simp [frame,hr,H.root,a₁,a₂,hF P₃ V₀]
  constructor
  · field_simp
  · unfold spin
    field_simp
    linear_combination (h^2 + a^2 - a^2*(1-x U₂^2) + weight a x) * F x V₀ P₃ * he

/-- The generator flux is a sum of the two physical transverse
squares. All dependence on unconstrained radial components cancels. -/
theorem generator_flux_eq (H : Horizon M a Q h) (hr : x R₁ = h)
    (hy : 0 < 1-x U₂ ^ 2) (hF : ∀ i j, F x i j = -F x j i) :
    generatorFlux M a Q h F x =
      (1-x U₂ ^ 2) / (weight a x * (h^2+a^2)) *
        ((h^2+a^2)*F x V₀ U₂+a*F x P₃ U₂)^2 +
      weight a x / ((h^2+a^2)*(1-x U₂ ^ 2)) * (F x V₀ P₃)^2 := by
  have hs := (scale_pos H hr).ne'
  have hb : h^2+a^2 ≠ 0 := by have := H.nonzero; positivity
  have d := density_components H hr hy hF
  rw [generatorFlux,flux_row M a Q hF,d.1,d.2,spin]
  field_simp

/-- Pointwise positivity of energy relative to the horizon generator. -/
theorem generator_nonneg (H : Horizon M a Q h) (hr : x R₁ = h)
    (hy : 0 < 1-x U₂ ^ 2) (hF : ∀ i j, F x i j = -F x j i) :
    0 ≤ generatorFlux M a Q h F x := by
  rw [generator_flux_eq H hr hy hF]
  have := scale_pos H hr
  positivity

end PhyslibElectromagnetism.Curved.Superradiance
