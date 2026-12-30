/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RadialHamilton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local canonical equations and horizon coordinates

The regularity assumptions are local to an ordinary stationary chart.
The angular and radial first integrals and the logarithmic V rate
are consequences of the original, unseparated Hamilton equations.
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

namespace Canonical

variable {T t : ℝ} {r j w K : ℝ → ℝ}

/-- Functions in a local stationary Hamilton chart. The time,
azimuthal momentum and charge signs agree with Orbits.ham. -/
structure Data where
  E : ℝ
  L : ℝ
  q : ℝ
  μ : ℝ
  time : ℝ → ℝ
  pr : ℝ → ℝ
  θ : ℝ → ℝ
  pθ : ℝ → ℝ

variable (d : Data)

/-- Add the separation constant determined from the polar equations. -/
def Data.integrals (C : ℝ) : Integrals := ⟨d.E,d.L,d.q,d.μ,C⟩

/-- Local Hamilton equations in an ordinary chart. Only the definition
of K and w, not their evolution, is part of the hypotheses. -/
structure At (M a Q t : ℝ) (r j w K : ℝ → ℝ) : Prop where
  shell : (d.integrals (K t)).ShellAt M a Q (r t) (d.pr t) (d.θ t) (d.pθ t)
  clock : j t = (Orbits.sigma a (r t) (d.θ t))⁻¹
  radial : w =ᶠ[𝓝 t] fun u => delta M a Q (r u) * d.pr u
  polar : K =ᶠ[𝓝 t] fun u => Orbits.carter a d.E d.L d.μ (d.θ u) (d.pθ u)
  time : HasDerivAt d.time (-deriv (fun e =>
    Orbits.ham M a Q d.q e d.L (r t) (d.pr t) (d.θ t) (d.pθ t)) d.E / 2) t
  position : HasDerivAt r (deriv (fun p =>
    Orbits.ham M a Q d.q d.E d.L (r t) p (d.θ t) (d.pθ t)) (d.pr t) / 2) t
  momentum : HasDerivAt d.pr (-deriv (fun s =>
    Orbits.ham M a Q d.q d.E d.L s (d.pr t) (d.θ t) (d.pθ t)) (r t) / 2) t
  latitude : HasDerivAt d.θ (deriv (Orbits.ham M a Q d.q d.E d.L (r t) (d.pr t) (d.θ t))
    (d.pθ t) / 2) t
  polarMom : HasDerivAt d.pθ (-deriv (fun θ =>
    Orbits.ham M a Q d.q d.E d.L (r t) (d.pr t) θ (d.pθ t)) (d.θ t) / 2) t

variable {d}

/-- The full polar Hamilton equations give zero Carter derivative. -/
theorem At.carter (z : At d M a Q t r j w K) : HasDerivAt K 0 t := by
  have he := Orbits.carter_deriv (μ2 := d.μ) (M := M) (Q := Q)
    z.shell.polar z.shell.area (by rw [Integrals.same_delta]; exact z.shell.horizon)
    z.shell.norm z.latitude z.polarMom
  exact he.congr_of_eventuallyEq z.polar

/-- Positivity even without a strictly positive polar kinetic term. -/
theorem At.nonnegative (z : At d M a Q t r j w K) (hm : 0 ≤ d.μ) : 0 ≤ K t := by
  rw [z.polar.eq_of_nhds]
  unfold Orbits.carter Orbits.angular
  positivity

/-- All three radial identities in affine time. -/
theorem At.evolve (z : At d M a Q t r j w K) :
    HasDerivAt r (j t*w t) t ∧
    HasDerivAt w (j t*(d.integrals (K t)).accel M a Q (r t)) t ∧
    w t^2 = (d.integrals (K t)).R M a Q (r t) := by
  have hx := z.shell
  rw [z.clock, z.radial.eq_of_nhds]
  refine ⟨z.position.congr_deriv ?_, (hx.mino z.position z.momentum).congr_of_eventuallyEq z.radial,
    (d.integrals (K t)).shell hx.polar hx.area
      (by rw [Integrals.same_delta]; exact hx.horizon) hx.norm hx.carter⟩
  simpa only [Data.integrals,div_eq_inv_mul] using hx.radial

/-- A local chart identity for V. The base point of the radial
integral can be changed by a constant shift of the time origin. -/
def Exponential (d : Data) (M a Q h t : ℝ) (r V : ℝ → ℝ) :=
  ∃ C : ℝ, (fun u => Real.log (V u)) =ᶠ[𝓝 t] fun u =>
    C + Integrals.κ M a h * (d.time u +
      Ingoing.primitive M a Q (r t) (Ingoing.numerator a V₀) (r u))

private theorem shift {s : ℝ} (hd : delta M a Q s ≠ 0) :
    HasDerivAt (Ingoing.primitive M a Q s (Ingoing.numerator a V₀))
      ((s^2+a^2)/delta M a Q s) s := by
  have hf : Continuous (Ingoing.numerator a V₀) := by unfold Ingoing.numerator; split_ifs <;> fun_prop
  have hc : Continuous (delta M a Q) := by unfold delta; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (by simp)
    ((hf.measurable.div hc.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    (hf.continuousAt.div hc.continuousAt hd)

/-- Differentiate the actual integrated coordinate change, using the
Hamilton equations for the time and radial coordinates. -/
theorem At.speed {V : ℝ → ℝ} (z : At d M a Q t r j w K) (he : Exponential d M a Q h t r V)
    (hv : DifferentiableAt ℝ V t) (hn : V t ≠ 0) :
    logRate V t = (d.integrals (K t)).speed M a Q h (r t) (j t) (w t) := by
  obtain ⟨C,hC⟩ := he
  have hd := (((z.time.add ((shift z.shell.horizon).comp t z.position)).const_mul
    (Integrals.κ M a h)).const_add C).congr_of_eventuallyEq hC
  rw [logRate,(hv.hasDerivAt.log hn).unique hd,z.clock,z.radial.eq_of_nhds]
  exact z.shell.advanced h

end Canonical

end PhyslibElectromagnetism.Curved.Kruskal
