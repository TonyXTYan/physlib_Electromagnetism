/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.AdvancedCoordinates
public import PhyslibElectromagnetism.Curved.IngoingGamma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Kerr–Newman horizon geometry and the first law

Use the advanced metric to compute the signed surface gravity and
the area of a section at fixed v. Integrate one azimuthal period,
omitting the polar axes of measure zero. The first law below concerns
differentiable paths within the Kerr–Newman family, including paths of
extremal solutions. It uses G = c = 1 and angular momentum J = Ma.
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


open MeasureTheory

/-- The factorisation used by the SRKit and GRKit horizon checks,
written without division by the outer radius. -/
theorem roots {r : ℝ} (h : a^2 + Q^2 ≤ M^2) :
    delta M a Q r = 0 ↔
      r = M + Real.sqrt (M^2 - (a^2 + Q^2)) ∨
      r = M - Real.sqrt (M^2 - (a^2 + Q^2)) := by
  let d := Real.sqrt (M^2 - (a^2 + Q^2))
  have hd : d^2 = M^2 - (a^2 + Q^2) := Real.sq_sqrt (sub_nonneg.mpr h)
  rw [show delta M a Q r = (r - (M+d)) * (r - (M-d)) by
    unfold delta
    linear_combination hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]

set_option maxHeartbeats 2000000 in
/-- Non-affinity ∇χχ = κχ for χ = ∂ᵥ + Ω ∂ψ with Ω held fixed.
This computes the signed surface gravity (r−M)/(r²+a²), including
zero on an extremal horizon. The partial derivatives of these constant
components vanish. -/
theorem surface_gravity (hx : regular a x) (hd : delta M a Q (x R₁) = 0) (k : Idx) :
    let χ := generator (omega a (x R₁))
    (∑ i, ∑ j, (chart M a Q).christoffel x k i j * χ i * χ j) =
      (x R₁ - M) / (x R₁ ^ 2 + a^2) * χ k := by
  have hb := (radius_pos hx).ne'
  have hs := hx.1
  simp only [christoffel hx, sum4]
  fin_cases k <;> simp [connection, Jet.C, Jet.coord, generator, omega, hd] <;>
    field_simp <;> unfold weight sigma <;> ring

/-- Area density of the induced metric on a section at fixed v and r. -/
def areaDensity (M a Q r u : ℝ) :=
  let z : SpaceTime 3 := ⟨fun i => if i = R₁ then r else if i = U₂ then u else 0⟩
  let g := metric M a Q z
  Real.sqrt (g U₂ U₂ * g P₃ P₃ - g U₂ P₃ * g P₃ U₂)

/-- Area of a section with a 2π-periodic azimuth. -/
def area (M a Q r : ℝ) :=
  2 * Real.pi * ∫ u in Set.Ioo (-1 : ℝ) 1, areaDensity M a Q r u

/-- The area density is constant in u on any nonzero horizon. -/
theorem area_density {r u : ℝ} (hr : r ≠ 0) (hd : delta M a Q r = 0)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) : areaDensity M a Q r u = r^2 + a^2 := by
  have hy : 0 < 1 - u^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)]
  have hs : 0 < sigma a r u := by unfold sigma; positivity
  simp [areaDensity, metric, weight, frame, hd]
  conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ r^2 + a^2 by positivity)]
  congr 1
  field_simp

/-- The metric integral gives 4π(r²+a²) on both nonzero roots. -/
theorem area_eq {r : ℝ} (hr : r ≠ 0) (hd : delta M a Q r = 0) :
    area M a Q r = 4 * Real.pi * (r^2 + a^2) := by
  unfold area
  rw [setIntegral_congr_fun measurableSet_Ioo
    (show Set.EqOn (areaDensity M a Q r) (fun _ => r^2 + a^2) (Set.Ioo (-1 : ℝ) 1)
      from fun _ hu => area_density hr hd hu)]
  simp [Real.volume_real_Ioo]
  ring

/-- Smarr relation with the signed non-affinity, angular velocity
and electric potential of the advanced generator. -/
theorem smarr {r : ℝ} (hr : r ≠ 0) (hd : delta M a Q r = 0) :
    M = (r-M)/(r^2+a^2) * area M a Q r / (4*Real.pi) +
      2 * omega a r * (M*a) + Q*r/(r^2+a^2) * Q := by
  rw [area_eq hr hd]
  unfold omega
  have hb : 0 < r^2 + a^2 := by positivity
  have hp := Real.pi_pos
  field_simp
  unfold delta at hd
  linear_combination -r * hd

/-- First law along any differentiable family of nonzero horizon
radii. Both the area derivative and angular momentum derivative here
are derivatives of the actual functions of the varying parameters. -/
theorem first_law {m b q r : ℝ → ℝ} {t dm db dq dr : ℝ}
    (hm : HasDerivAt m dm t) (hb : HasDerivAt b db t) (hq : HasDerivAt q dq t)
    (hr : HasDerivAt r dr t) (hn : r t ≠ 0)
    (hd : ∀ᶠ s in 𝓝 t, delta (m s) (b s) (q s) (r s) = 0) :
    dm = (r t - m t)/(r t ^ 2 + b t ^ 2) / (8*Real.pi) *
        _root_.deriv (fun s => area (m s) (b s) (q s) (r s)) t +
      omega (b t) (r t) * _root_.deriv (fun s => m s * b s) t +
      q t*r t/(r t ^ 2 + b t ^ 2) * dq := by
  have hA : (fun s => area (m s) (b s) (q s) (r s)) =ᶠ[𝓝 t]
      fun s => 4 * Real.pi * (r s ^ 2 + b s ^ 2) := by
    filter_upwards [hd, hr.continuousAt.eventually_ne hn] with s hs hne
    exact area_eq hne hs
  have hD := (((hr.pow 2).add (hb.pow 2)).sub ((hm.const_mul 2).mul hr)).add (hq.pow 2)
  have dz := hD.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hd)
  have hB : 0 < r t ^ 2 + b t ^ 2 := by positivity
  have hp := Real.pi_pos
  have dA := (((hr.pow 2).add (hb.pow 2)).const_mul (4*Real.pi)).deriv
  have dJ := (hm.mul hb).deriv
  change _root_.deriv (fun s => m s * b s) t = dm * b t + m t * db at dJ
  simp only [Pi.add_apply, Pi.pow_apply] at dA
  rw [hA.deriv_eq, dA, dJ]
  unfold omega
  norm_num at dz ⊢
  field_simp
  linear_combination -4 * r t * dz

end PhyslibElectromagnetism.Curved.Ingoing
