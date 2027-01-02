/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RateControl
public import PhyslibElectromagnetism.Curved.GlobalRadius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No finite regular escape for the separated equations

For nonzero charge a continuous finite Ricci square at a hypothetical
endpoint bounds the reciprocal of Σ. The radial equations then force
the radius and momentum to approach finite values. Choose the family
containing that limiting radius. Continuity fixes its level and the
signed rate estimates give compactness of the final segment.

The hypotheses are the separated equations of motion. We make no
assumption of bounded coordinates, finitely many horizon crossings
or existence of limits for the angles. The theorem does not assume
that an arbitrary topological extension supplies such a trajectory.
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

variable {k T : ℝ} {I : Set ℝ}
open Spherical

variable {g : Integrals} {r j w : ℝ → ℝ}

/-- The U coordinate on a spherical family. -/
def Ucoord (z : Shell a h I) := z.val.2.1.2

/-- The V coordinate on a spherical family. -/
def Vcoord (z : Shell a h I) := z.val.2.1.1

/-- A bounded level and finite limits for both coordinate magnitudes
place the final segment in a single bounded box. -/
theorem end_box {z : ℝ → Shell a h I} {n : ℤ}
    (hn : ∀ᶠ t in 𝓝[<] T, (z t).val.1 = n)
    (he : ends T (Ucoord ∘ z) (Vcoord ∘ z)) :
    ∃ N B, ∀ᶠ t in 𝓝[<] T, (z t).val ∈ box N B := by
  obtain ⟨u,v,hu,hv⟩ := he
  refine ⟨|n|, max (u+1) (v+1), ?_⟩
  filter_upwards [hn,hu (gt_mem_nhds (show u < u+1 by linarith)),
    hv (gt_mem_nhds (show v < v+1 by linarith))] with t ht hu' hv'
  refine ⟨?_, ⟨abs_le.mp ((le_of_lt hv').trans (le_max_right _ _)),
    abs_le.mp ((le_of_lt hu').trans (le_max_left _ _))⟩, mem_univ _⟩
  rw [ht]
  exact ⟨neg_abs_le _, le_abs_self _⟩

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y]

/-- A final segment with a fixed chart family. The differential
equations are required only sufficiently close to the endpoint. -/
def obeys (M a Q h T : ℝ) (g : Integrals) (r j w : ℝ → ℝ)
    (f : Shell a h I → E) (γ : ℝ → E) :=
  ∀ z : ℝ → Shell a h I, (∀ᶠ t in 𝓝[<] T, f (z t) = γ t) →
    ∀ᶠ t in 𝓝[<] T, r t ≠ h →
      DifferentiableAt ℝ (Ucoord ∘ z) t ∧ DifferentiableAt ℝ (Vcoord ∘ z) t ∧
      logRate (Vcoord ∘ z) t = g.speed M a Q h (r t) (j t) (w t)

/-- Compactness argument for one complete family, including every
level and both axes. -/
theorem family_endpoint {γ : ℝ → E} {F : E → Y} {y : Y} {b d : ℝ}
    (hq : Q ≠ 0) (H : Simple M a Q h) (hk : g.μ*h^2+g.K ≠ 0)
    (m : g.Motion M a Q T r j w)
    (hj : Tendsto j (𝓝[<] T) (𝓝 d)) (hr : Tendsto r (𝓝[<] T) (𝓝 b))
    (ho : b+h-2*M ≠ 0) (hi : I ∈ 𝓝 b)
    {f : Shell a h I → E} (hf : IsOpenEmbedding f)
    (hc : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t)
    (ha : ∀ᶠ t in 𝓝[<] T, γ t ∈ range f)
    (hd : obeys M a Q h T g r j w f γ)
    (hs : ∀ t z, f z = γ t → radius h (base z) = r t ∧ j t = (scale a h (base z))⁻¹)
    (hF : Continuous F) (hy : Tendsto (F ∘ γ) (𝓝[<] T) (𝓝 y)) :
    y ∈ range F := by
  obtain ⟨z,n,hz,hn⟩ := fixed_level hf hc ha
  have hR : g.Rates M a Q h T r j w (Ucoord ∘ z) (Vcoord ∘ z) := by
    refine ⟨?_, hd z hz⟩
    filter_upwards [hz] with t ht
    rw [← (hs t _ ht).1]
    change _ = h + ((Ucoord ∘ z) t * (Vcoord ∘ z) t) - h
    ring
  obtain ⟨N,B,hB⟩ := end_box hn (hR.control H m hk hj hr ho)
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let C := 4*Q^4*(d+1)^4
  have hK := (compact_lift a h hq Metric.isClosed_closedBall hsub N B C).image
    (hF.comp hf.continuous)
  suffices y ∈ (F ∘ f) '' ((fun z : Shell a h I => z.val) ⁻¹'
      slab a h Q (Metric.closedBall b ε) N B C) by
    obtain ⟨x,_,he⟩ := this
    exact ⟨f x,he⟩
  apply hK.isClosed.mem_of_tendsto hy
  filter_upwards [hz,hB,hr (Metric.closedBall_mem_nhds b hε),
    hj (gt_mem_nhds (show d < d+1 by linarith)),m.positive] with t ht hb hr' hj' hp
  obtain ⟨hrz,hjz⟩ := hs t _ ht
  refine ⟨z t, ⟨hb, hrz.symm ▸ hr', ?_⟩, congrArg F ht⟩
  have hs' : 0 < scale a h (base (z t)) := by rw [hjz] at hp; exact inv_pos.mp hp
  have hj' : (scale a h (base (z t)))⁻¹ ≤ d+1 := hjz.symm.trans_le (le_of_lt hj')
  have he : 1 ≤ (d+1)*scale a h (base (z t)) := (inv_le_iff_one_le_mul₀ hs').mp hj'
  have hn' := pow_le_pow_left₀ zero_le_one he 4
  rw [one_pow, mul_pow] at hn'
  change 4*Q^4 ≤ 4*Q^4*(d+1)^4*scale a h (base (z t))^4
  rw [mul_assoc (4*Q^4)]
  exact le_mul_of_one_le_right (by positivity) hn'

namespace Pair

variable {p : Pair M a Q h k} {γ : ℝ → p.Spacetime}

/-- The separated test-particle system on a final interval. Its
kinetic variables are r, w = Σ dr/dτ and the two signed exponential
coordinates in whichever family contains that interval. All angles
remain free subject to the equations through Σ. This class contains
the solutions of the full separated equations, and needs no polar
evolution assumption. -/
structure Orbit (p : Pair M a Q h k) (g : Integrals) (T : ℝ) (γ : ℝ → p.Spacetime)
    (w : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t
  radius : ∀ᶠ t in 𝓝[<] T, HasDerivAt (p.radial ∘ γ) (p.clock (γ t)*w t) t
  momentum : ∀ᶠ t in 𝓝[<] T, HasDerivAt w (p.clock (γ t)*g.accel M a Q (p.radial (γ t))) t
  energy : ∀ᶠ t in 𝓝[<] T, w t ^ 2 = g.R M a Q (p.radial (γ t))
  outer : obeys M a Q h T g (p.radial ∘ γ) (p.clock ∘ γ) w (Weld.left p.join.physical) γ
  inner : obeys M a Q k T g (p.radial ∘ γ) (p.clock ∘ γ) w (Weld.right p.join.physical) γ

/-- Angular bounds follow from the unit sphere constraint on the quotient. -/
theorem Orbit.radial_motion (v : p.Orbit g T γ w) :
    g.Motion M a Q T (p.radial ∘ γ) (p.clock ∘ γ) w :=
  ⟨v.radius, v.momentum, v.energy, Eventually.of_forall fun t => (p.clock_bounds (γ t)).1,
    Eventually.of_forall fun t => (p.clock_bounds (γ t)).2.1,
    Eventually.of_forall fun t => (p.clock_bounds (γ t)).2.2⟩

/-- No finite affine endpoint of a nondegenerate separated trajectory
can be new in a Hausdorff extension if the Ricci contraction has a
finite limit. For nonzero charge this eliminates escape through
unbounded levels, unbounded signed coordinates and the ring at once. -/
theorem Orbit.no_escape (v : p.Orbit g T γ w) (hq : Q ≠ 0)
    (hh : g.μ*h^2+g.K ≠ 0) (hk : g.μ*k^2+g.K ≠ 0)
    {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
    (hy : Tendsto (F ∘ γ) (𝓝[<] T) (𝓝 y))
    {c : ℝ} (hc : Tendsto (p.invariant ∘ γ) (𝓝[<] T) (𝓝 c)) : y ∈ range F := by
  obtain ⟨d,hj⟩ := p.clock_limit hq hc
  obtain ⟨b,_,hr,_⟩ := v.radial_motion.limits hj
  have hs := p.sum_roots
  rcases lt_or_ge k b with hl | hl
  · refine family_endpoint hq p.outer hh v.radial_motion hj hr (by linarith)
      (Ioi_mem_nhds hl) (Weld.left_open p.join.physical) v.regular
      ((hr.eventually (lt_mem_nhds hl)).mono fun t ht =>
        p.outer_range _ ht) v.outer ?_ hF hy
    intro t z e
    rw [Function.comp_apply, Function.comp_apply, ← e]
    exact ⟨rfl,rfl⟩
  · have hu := hl.trans_lt p.ordered
    refine family_endpoint hq p.inner hk v.radial_motion hj hr (by linarith)
      (Iio_mem_nhds hu) (Weld.right_open p.join.physical) v.regular
      ((hr.eventually (gt_mem_nhds hu)).mono fun t ht =>
        p.inner_range _ ht) v.inner ?_ hF hy
    intro t z e
    rw [Function.comp_apply, Function.comp_apply, ← e]
    exact ⟨rfl,rfl⟩

/-- In particular all positive-mass separated trajectories with
nonnegative Carter constant are protected, for every particle charge
and for both signs of the radial momentum. -/
theorem Orbit.endpoint (v : p.Orbit g T γ w) (hq : Q ≠ 0)
    (hm : 0 < g.μ) (hk : 0 ≤ g.K)
    {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
    (hy : Tendsto (F ∘ γ) (𝓝[<] T) (𝓝 y))
    {S : Y → ℝ} (hs : ContinuousAt S y) (he : ∀ z, S (F z) = p.invariant z) :
    y ∈ range F :=
  v.no_escape hq (g.timelike hm hk (p.positive.trans p.ordered)) (g.timelike hm hk p.positive)
    hF hy ((hs.tendsto.comp hy).congr (fun t => he (γ t)))

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
