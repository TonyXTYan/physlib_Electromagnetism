/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NoEscape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From minimal coupling to the radial continuation equations

Differentiate the full charged Boyer–Lindquist Hamiltonian through
its separated expression. Subtracting the on-shell value first
eliminates all derivatives of its denominator. No division by the
radial momentum is needed, even at turning points.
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

namespace Integrals

variable {T r₀ j₀ w₀ : ℝ} {r j w U V : ℝ → ℝ}
variable (g : Integrals)

variable {s p θ y : ℝ}

/-- The radial coordinate and conjugate momentum on a regular mass
shell with the indicated polar data. -/
structure ShellAt (g : Integrals) (M a Q s p θ y : ℝ) : Prop where
  polar : Real.sin θ ≠ 0
  area : Orbits.sigma a s θ ≠ 0
  horizon : delta M a Q s ≠ 0
  norm : Orbits.ham M a Q g.q g.E g.L s p θ y = -g.μ
  carter : Orbits.carter a g.E g.L g.μ θ y = g.K

variable {g}

/-- The radial polynomials in the two coordinate implementations agree. -/
theorem same_delta (M a Q s : ℝ) : Orbits.delta M a Q s = delta M a Q s := by
  unfold Orbits.delta delta
  ring

/-- Write the Hamiltonian error as a difference of squares on all
nearby regular states with the same angular data. -/
theorem residual (hs : Real.sin θ ≠ 0) (hS : Orbits.sigma a s θ ≠ 0)
    (hd : delta M a Q s ≠ 0) (hk : Orbits.carter a g.E g.L g.μ θ y = g.K) (p : ℝ) :
    Orbits.ham M a Q g.q g.E g.L s p θ y + g.μ =
      ((delta M a Q s * p)^2 - g.R M a Q s) / (Orbits.sigma a s θ * delta M a Q s) := by
  have h := Orbits.separation (q := g.q) (E := g.E) (L := g.L) (p := y) (pr := p)
    hs hS (M := M) (Q := Q) (by rwa [same_delta])
  rw [same_delta] at h
  unfold R P
  rw [← hk,Orbits.carter,eq_div_iff (mul_ne_zero hS hd)]
  have e : Orbits.sigma a s θ = s^2+a^2*Real.cos θ^2 := rfl
  field_simp at h
  linear_combination h + g.μ * delta M a Q s * e

/-- Derivative of Δ. -/
theorem delta_rate (M a Q s : ℝ) :
    HasDerivAt (delta M a Q) (2*(s-M)) s := by
  have d := hasDerivAt_id' s
  exact (((((d.pow 2).add_const (a^2)).sub (d.const_mul (2*M))).add_const (Q^2))).congr_deriv
    (by push_cast; ring)

/-- Actual Hamiltonian partial derivative with respect to pᵣ. -/
theorem ShellAt.radial (z : g.ShellAt M a Q s p θ y) :
    deriv (fun x => Orbits.ham M a Q g.q g.E g.L s x θ y) p / 2 =
      delta M a Q s * p / Orbits.sigma a s θ := by
  have he : (fun x => Orbits.ham M a Q g.q g.E g.L s x θ y) =
      fun x => ((delta M a Q s*x)^2-g.R M a Q s)/(Orbits.sigma a s θ * delta M a Q s)-g.μ :=
    funext fun x => eq_sub_of_add_eq (residual z.polar z.area z.horizon z.carter x)
  have d := ((((((hasDerivAt_id' p).const_mul (delta M a Q s)).pow 2).sub_const
    (g.R M a Q s)).div_const (Orbits.sigma a s θ * delta M a Q s)).sub_const g.μ)
  simp only [Pi.pow_apply] at d
  rw [he,d.deriv]
  have hS := z.area
  have hd := z.horizon
  push_cast
  field_simp

/-- Hamiltonian radial force from the full inverse metric, with the
mass shell used at the point of differentiation only. -/
theorem ShellAt.force (z : g.ShellAt M a Q s p θ y) :
    -deriv (fun x => Orbits.ham M a Q g.q g.E g.L x p θ y) s / 2 =
      (g.accel M a Q s - 2*(s-M)*delta M a Q s*p^2)/(Orbits.sigma a s θ * delta M a Q s) := by
  have dS : HasDerivAt (fun x => Orbits.sigma a x θ) (2*s) s := by
    apply (((hasDerivAt_id' s).pow 2).add_const (a^2*Real.cos θ^2)).congr_deriv
    push_cast
    ring
  have dD := delta_rate M a Q s
  have hS := z.area
  have hd := z.horizon
  have h0 : (delta M a Q s*p)^2-g.R M a Q s = 0 :=
    sub_eq_zero.mpr (g.shell z.polar hS (by rwa [same_delta]) z.norm z.carter)
  have dn := ((dD.mul_const p).pow 2).sub (g.derivative M a Q s)
  have dd := dS.mul dD
  have ds := ((dn.div dd (mul_ne_zero hS hd)).sub_const g.μ)
  have he : (fun x => Orbits.ham M a Q g.q g.E g.L x p θ y) =ᶠ[𝓝 s]
      fun x => ((delta M a Q x*p)^2 - g.R M a Q x)/(Orbits.sigma a x θ * delta M a Q x)-g.μ := by
    filter_upwards [dS.continuousAt.eventually_ne hS, dD.continuousAt.eventually_ne hd] with x hx hu
    exact eq_sub_of_add_eq (residual z.polar hx hu z.carter p)
  rw [(ds.congr_of_eventuallyEq he).deriv]
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,h0,zero_mul,sub_zero]
  push_cast
  field_simp
  ring

/-- Hamilton's time equation uses minus the derivative in E since
the canonical time momentum is −E. -/
theorem ShellAt.time (z : g.ShellAt M a Q s p θ y) :
    -deriv (fun e => Orbits.ham M a Q g.q e g.L s p θ y) g.E / 2 =
    ((s^2+a^2)*g.P a Q s/delta M a Q s +
      (a*g.L - g.E*(s^2+a^2-Orbits.sigma a s θ)))/Orbits.sigma a s θ := by
  have hS := z.area
  have hd := z.horizon
  have hs := z.polar
  have he : (fun e => Orbits.ham M a Q g.q e g.L s p θ y) = fun e =>
      (delta M a Q s*p^2 - Orbits.radial a Q g.q e g.L s^2/delta M a Q s +
        (y^2+Orbits.angular a e g.L θ))/Orbits.sigma a s θ := by
    funext e
    rw [eq_div_iff hS,mul_comm,← same_delta]
    exact Orbits.separation hs hS (by rwa [same_delta])
  have de := hasDerivAt_id' g.E
  have dr := ((((de.mul_const (s^2+a^2)).sub_const (a*g.L)).sub_const (g.q*Q*s)).pow 2)
  have du := ((((de.const_mul a).mul_const (Real.sin θ)).sub_const (g.L/Real.sin θ)).pow 2)
  have d := (((hasDerivAt_const g.E (delta M a Q s*p^2)).sub
    (dr.div_const (delta M a Q s))).add (du.const_add (y^2))).div_const (Orbits.sigma a s θ)
  rw [he]
  have ht : s^2+a^2-Orbits.sigma a s θ = a^2 * Real.sin θ ^ 2 := by
    unfold Orbits.sigma
    linear_combination -a^2 * Real.sin_sq_add_cos_sq θ
  rw [ht]
  unfold Orbits.radial Orbits.angular
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at d
  rw [d.deriv]
  unfold P Orbits.radial
  push_cast
  field_simp
  ring

/-- Two Hamilton equations give the nonsingular Mino momentum
equation. Both sides are defined at a radial turning point. -/
theorem ShellAt.mino {t : ℝ} {p r : ℝ → ℝ} (z : g.ShellAt M a Q (r t) (p t) θ y)
    (hr : HasDerivAt r
      (deriv (fun x => Orbits.ham M a Q g.q g.E g.L (r t) x θ y) (p t)/2) t)
    (hp : HasDerivAt p
      (-deriv (fun x => Orbits.ham M a Q g.q g.E g.L x (p t) θ y) (r t)/2) t) :
    HasDerivAt (fun u => delta M a Q (r u)*p u)
      ((Orbits.sigma a (r t) θ)⁻¹ * g.accel M a Q (r t)) t := by
  rw [z.radial] at hr
  rw [z.force] at hp
  apply ((((delta_rate M a Q _).comp t hr).mul hp)).congr_deriv
  have hd := z.horizon
  have hs := z.area
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The advanced chart adds (r²+a²)dr/Δ to the stationary time.
The resulting velocity, multiplied by surface gravity, is the rate
in the exponential chart. -/
theorem ShellAt.advanced (z : g.ShellAt M a Q s p θ y) (h : ℝ) :
    κ M a h * (-deriv (fun e => Orbits.ham M a Q g.q e g.L s p θ y) g.E / 2 +
      (s^2+a^2)/delta M a Q s *
        (deriv (fun x => Orbits.ham M a Q g.q g.E g.L s x θ y) p/2)) =
    g.speed M a Q h s (Orbits.sigma a s θ)⁻¹ (delta M a Q s*p) := by
  rw [z.time,z.radial,speed,inv_inv]
  ring

end Integrals

end PhyslibElectromagnetism.Curved.Kruskal
