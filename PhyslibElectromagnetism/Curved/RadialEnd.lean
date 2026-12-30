/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.AffineEnd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine bounds from the Kerr–Newman mass shell

We retain charge in the separated equations. For a neutral particle
these are the timelike or null geodesic integrals. The first-order
equation for the radial momentum has no division by Δ or a radial
velocity. The bounds are independent of the sign of r and do not
require an initial upper bound on radius.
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

/-- Conserved data for a test particle. The entries are canonical
energy and azimuthal angular momentum, particle charge, squared mass
and Carter's separation constant in the convention of Orbits. -/
structure Integrals where
  E : ℝ
  L : ℝ
  q : ℝ
  μ : ℝ
  K : ℝ

namespace Integrals

variable (g : Integrals) {T : ℝ} {r j w : ℝ → ℝ}

/-- Radial momentum shift P with the minimal electromagnetic coupling. -/
def P (a Q r : ℝ) := Orbits.radial a Q g.q g.E g.L r

/-- The radial potential R giving the squared Mino velocity. -/
def R (M a Q r : ℝ) := g.P a Q r ^ 2 - delta M a Q r * (g.μ*r^2+g.K)

/-- Half the derivative of R, the acceleration in Mino time. -/
def accel (M a Q r : ℝ) :=
  g.P a Q r * (2*g.E*r - g.q*Q) - (r-M)*(g.μ*r^2+g.K) - delta M a Q r * g.μ*r

/-- Differentiation of the quartic, valid even at a root. -/
theorem derivative (M a Q r : ℝ) : HasDerivAt (g.R M a Q) (2*g.accel M a Q r) r := by
  unfold R accel P Orbits.radial delta
  have dr := hasDerivAt_id' r
  have dP := ((((dr.pow 2).add_const (a^2)).const_mul g.E).sub_const (a*g.L)).sub
    (dr.const_mul (g.q*Q))
  have dD := ((((dr.pow 2).add_const (a^2)).sub (dr.const_mul (2*M))).add_const (Q^2))
  have dC := ((dr.pow 2).const_mul g.μ).add_const g.K
  apply ((dP.pow 2).sub (dD.mul dC)).congr_deriv
  simp only [Pi.pow_apply, Pi.sub_apply]
  push_cast
  ring

/-- The horizon value of R is a perfect square. -/
theorem horizon (H : Simple M a Q h) : g.R M a Q h = g.P a Q h ^ 2 := by
  simp [R,H.root]

/-- The charged Hamiltonian implies this radial equation in any
regular Boyer–Lindquist patch. -/
theorem shell {θ p r pr : ℝ} (hs : Real.sin θ ≠ 0) (hS : Orbits.sigma a r θ ≠ 0)
    (hd : Orbits.delta M a Q r ≠ 0)
    (hm : Orbits.ham M a Q g.q g.E g.L r pr θ p = -g.μ)
    (hc : Orbits.carter a g.E g.L g.μ θ p = g.K) :
    (delta M a Q r * pr)^2 = g.R M a Q r := by
  have hh := (Orbits.potentials hs hS hd hm).1
  rw [hc] at hh
  rw [R, show delta M a Q r = Orbits.delta M a Q r by unfold delta Orbits.delta; ring]
  exact hh

private def normal (M a Q : ℝ) (z : ℝ × ℝ × ℝ) :=
  (g.E*(z.2.2 + a^2*z.1) - a*g.L*z.1 - g.q*Q*z.2.1)^2 -
    (z.2.2 + a^2*z.1 - 2*M*z.2.1 + Q^2*z.1) * (g.μ*z.2.2 + g.K*z.1)

/-- When the reciprocal j of Σ stays bounded, the affine radial
speed jw is bounded uniformly over all radii satisfying the shell. -/
theorem speed_bound (M a Q C : ℝ) :
    ∃ B, ∀ r j w : ℝ, 0 ≤ j → j ≤ C → j*r^2 ≤ 1 → w^2 = g.R M a Q r → |j*w| ≤ B := by
  let F := g.normal M a Q
  have hc : Continuous F := by unfold F normal; fun_prop
  let D := Icc 0 C ×ˢ (Icc (-(1+C)) (1+C) ×ˢ Icc (0 : ℝ) 1)
  have hk : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := F) hc.continuousOn
  refine ⟨B+1, fun r j w hj hu hr he => ?_⟩
  have hl : |j*r| ≤ 1+C := by
    rw [abs_mul,abs_of_nonneg hj]
    have h : |r| ≤ r^2+1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h hj]
  have hs := hB (j, j*r, j*r^2) ⟨⟨hj,hu⟩, abs_le.mp hl, by positivity, hr⟩
  have eq : F (j, j*r, j*r^2) = (j*w)^2 := by
    rw [mul_pow, he]
    unfold F normal R P Orbits.radial delta
    dsimp only
    ring
  rw [eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hs
  nlinarith [sq_abs (j*w)]

/-- Separated radial evolution in affine time, with w = Σ dr/dτ and
j = 1/Σ. The last two inequalities follow from |cos θ| ≤ 1. -/
structure Motion (M a Q T : ℝ) (r j w : ℝ → ℝ) : Prop where
  radius : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (j t * w t) t
  momentum : ∀ᶠ t in 𝓝[<] T, HasDerivAt w (j t * g.accel M a Q (r t)) t
  energy : ∀ᶠ t in 𝓝[<] T, w t ^ 2 = g.R M a Q (r t)
  positive : ∀ᶠ t in 𝓝[<] T, 0 < j t
  lower : ∀ᶠ t in 𝓝[<] T, j t * r t ^ 2 ≤ 1
  upper : ∀ᶠ t in 𝓝[<] T, 1 ≤ j t * (r t ^ 2 + a^2)

variable {g} {c b l : ℝ}

/-- A finite limit of 1/Σ gives a finite limiting radius and momentum.
In particular the reciprocal cannot tend to zero in finite affine time. -/
theorem Motion.limits (m : g.Motion M a Q T r j w) (hj : Tendsto j (𝓝[<] T) (𝓝 c)) :
    ∃ b l, Tendsto r (𝓝[<] T) (𝓝 b) ∧ Tendsto w (𝓝[<] T) (𝓝 l) ∧
      0 < c ∧ l^2 = g.R M a Q b := by
  obtain ⟨B,hB⟩ := g.speed_bound M a Q (c+1)
  obtain ⟨b,hr⟩ := finite_end (v := fun t => j t * w t) m.radius (by
    refine ⟨B, ?_⟩
    filter_upwards [m.positive, m.lower, m.energy,
      hj (gt_mem_nhds (by linarith : c < c+1))] with t hp hl he hu
    exact hB _ _ _ hp.le (le_of_lt hu) hl he)
  have ha : Continuous (g.accel M a Q) := by unfold accel P Orbits.radial delta; fun_prop
  obtain ⟨l,hw⟩ := limit_end m.momentum (hj.mul (ha.continuousAt.tendsto.comp hr))
  have he : Continuous (g.R M a Q) := by unfold R P Orbits.radial delta; fun_prop
  refine ⟨b, l, hr, hw, ?_, tendsto_nhds_unique ((hw.pow 2).congr' m.energy)
    (he.continuousAt.tendsto.comp hr)⟩
  have hn : 1 ≤ c*(b^2+a^2) :=
    ge_of_tendsto (hj.mul ((hr.pow 2).add_const (a^2))) m.upper
  by_contra! hc
  linarith [mul_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ b^2+a^2 by positivity)]

/-- At a critical simple horizon the radial momentum has a nonzero
limiting derivative. This includes timelike orbits at any positive
root, and null orbits of positive Carter constant. -/
theorem critical (H : Simple M a Q h) (hp : g.P a Q h = 0)
    (hk : g.μ*h^2 + g.K ≠ 0) : g.accel M a Q h ≠ 0 := by
  simp only [accel, hp, H.root, zero_mul, sub_zero, zero_sub, neg_ne_zero]
  exact mul_ne_zero H.slope hk

/-- Neither a transverse crossing nor a critical turn permits
infinitely many late returns to the limiting simple horizon. -/
theorem Motion.off (m : g.Motion M a Q T r j w) (H : Simple M a Q h)
    (hk : g.μ*h^2 + g.K ≠ 0) (hj : Tendsto j (𝓝[<] T) (𝓝 c))
    (hr : Tendsto r (𝓝[<] T) (𝓝 h)) : ∀ᶠ t in 𝓝[<] T, r t ≠ h := by
  obtain ⟨b,l,hb,hw,hc,hR⟩ := m.limits hj
  obtain rfl := tendsto_nhds_unique hr hb
  have hw' : ∀ᶠ t in 𝓝[<] T, w t ≠ 0 := by
    by_cases hl : l = 0
    · have hp : g.P a Q h = 0 := by
        rw [hl,g.horizon H] at hR
        nlinarith
      have ha : Continuous (g.accel M a Q) := by unfold accel P Orbits.radial delta; fun_prop
      exact final_side m.momentum ((hj.mul (ha.continuousAt.tendsto.comp hr)).eventually_ne
        (mul_ne_zero hc.ne' (critical H hp hk))) 0
    exact hw.eventually_ne hl
  exact final_side m.radius ((m.positive.and hw').mono fun _ ht => mul_ne_zero ht.1.ne' ht.2) h

/-- The nondegeneracy hypothesis used for a turn is automatic for
positive mass squared, nonnegative Carter constant and positive root. -/
theorem timelike (g : Integrals) (hm : 0 < g.μ) (hk : 0 ≤ g.K) (hh : 0 < h) :
    g.μ*h^2 + g.K ≠ 0 := by positivity

end Integrals

end PhyslibElectromagnetism.Curved.Kruskal
