/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Crossing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transition between neighbouring Kerr–Newman regions

Take a separate copy of each region at every integer level. The two
components of the intermediate strip are distinguished by the sign of
V. On one component the transition preserves the level, on the other it
changes it by one. All coordinate transitions factor through the advanced
chart, so earlier metric and gauge comparisons apply on every level.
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
variable {k : ℝ} {I J : Set ℝ}

/-- The point at a bifurcation sphere with zero latitude coordinate
and zero azimuth. This supplies an explicit point on every level. -/
theorem at_origin (a : ℝ) (hh : 0 < h) : valid a h 0 := by
  simp [valid, scale, sigma, radius, offset, hh.ne']

/-- Change root at fixed advanced coordinates, preserving the sign of V. -/
def changeRoot (M a h k : ℝ) (x : SpaceTime 3) :=
  embed M a k (side x) (advanced M a h x)

/-- Physical radius is independent of the choice of root. -/
@[simp] theorem radius_change (M a h k : ℝ) (x : SpaceTime 3) :
    radius k (changeRoot M a h k x) = radius h x := by
  simp only [changeRoot, radius_embed]
  rfl

/-- The angular cosine is unchanged on the strip. -/
@[simp] theorem polar_change (M a h k : ℝ) (x : SpaceTime 3) :
    changeRoot M a h k x Z₂ = x Z₂ := by simp [changeRoot, embed, advanced]

/-- Analytic overlaps use the same signed half in both charts. -/
@[simp] theorem side_change (M a h k : ℝ) (x : SpaceTime 3) :
    side (changeRoot M a h k x) = side x := side_embed _ _ _ _ _

/-- Both descriptions give the very same advanced event. -/
theorem common (K : Simple M a Q k) (h : ℝ) (x : SpaceTime 3) :
    advanced M a k (changeRoot M a h k x) = advanced M a h x :=
  advanced_embed K _ _

/-- The change of root is reversible off the V = 0 branch. -/
theorem roundtrip (H : Simple M a Q h) (K : Simple M a Q k) (hv : x V₀ ≠ 0) :
    changeRoot M a k h (changeRoot M a h k x) = x := by
  change embed _ _ _ _ (advanced _ _ _ (changeRoot _ _ _ _ _)) = _
  rw [side_change, common K]
  exact embed_advanced H hv

/-- Fixed-sign components of the coordinate transition are analytic.
The sign is locally constant on the intermediate strip. -/
theorem analytic_change (M a h k : ℝ) (hv : x V₀ ≠ 0) (j : Idx) :
    AnalyticAt ℝ (fun z => changeRoot M a h k z j) x := by
  have hf : AnalyticAt ℝ (advanced M a h) x := by
    have e : AnalyticAt ℝ (fun z => Lorentz.Vector.equivPi 3 (advanced M a h z)) x :=
      analyticAt_pi_iff.mpr fun i => analytic_advanced M a h hv i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      ((Lorentz.Vector.equivPi 3).symm.analyticAt _).comp e
  apply ((analytic_embed M a k (side x) _ j).comp hf).congr
  filter_upwards [side_near hv] with z hz
  simp [changeRoot, hz]

/-- A member of one countable family of open regions, parametrised by
its root and the allowed radius interval. The angular variable here
is on the azimuthal cover and −1 < u < 1. -/
abbrev Region (a h : ℝ) (I : Set ℝ) :=
  {p : ℤ × SpaceTime 3 // radius h p.2 ∈ I ∧ valid a h p.2 ∧ p.2 Z₂ ∈ Ioo (-1) 1}

/-- The radial function is continuous even on both branches. -/
theorem radius_continuous (h : ℝ) : Continuous (radius h) := by
  unfold radius offset
  exact continuous_const.add ((Lorentz.Vector.coordCLM U₁).continuous.mul
    (Lorentz.Vector.coordCLM V₀).continuous)

/-- Each family consists of open subsets of the coordinate spaces. -/
theorem region_open (a h : ℝ) (ho : IsOpen I) :
    IsOpen {p : ℤ × SpaceTime 3 | radius h p.2 ∈ I ∧ valid a h p.2 ∧ p.2 Z₂ ∈ Ioo (-1) 1} := by
  have hz : Continuous (fun p : ℤ × SpaceTime 3 => p.2 Z₂) :=
    (Lorentz.Vector.coordCLM Z₂).continuous.comp continuous_snd
  have hr := (radius_continuous h).comp (continuous_snd (X := ℤ))
  have hs : Continuous (fun p : ℤ × SpaceTime 3 => scale a h p.2) :=
    (hr.pow 2).add (continuous_const.mul (hz.pow 2))
  exact (ho.preimage hr).inter (((isOpen_ne_fun hs continuous_const).inter
    (isOpen_ne_fun (continuous_const.sub (hz.pow 2)) continuous_const)).inter
      (isOpen_Ioo.preimage hz))

/-- A transition with the source and target roots omitted from each
other's domain. This is what separates neighbouring horizons. -/
structure Join (M a Q h k : ℝ) (I J : Set ℝ) where
  first : Simple M a Q h
  second : Simple M a Q k
  ih : h ∈ I
  jk : k ∈ J
  jh : h ∉ J
  ik : k ∉ I
  hi : IsOpen I
  hj : IsOpen J
  hp : 0 < h
  kp : 0 < k
  step : ℤ

namespace Join

variable (e : Join M a Q h k I J)

/-- The backward transition reverses the level shift. -/
def rev : Join M a Q k h J I :=
  ⟨e.second, e.first, e.jk, e.ih, e.ik, e.jh, e.hj, e.hi, e.kp, e.hp, -e.step⟩

/-- The common strip in the first chart. -/
def strip (_ : Join M a Q h k I J) : Set (Region a h I) :=
  {p | radius h p.val.2 ∈ J}

/-- The radial overlap defines an open subset. -/
theorem strip_open : IsOpen e.strip :=
  e.hj.preimage ((radius_continuous h).comp (continuous_snd.comp continuous_subtype_val))

/-- Both U and V are nonzero between the roots. -/
theorem nonzero (p : Region a h I) (hp : p ∈ e.strip) :
    p.val.2 U₁ ≠ 0 ∧ p.val.2 V₀ ≠ 0 := by
  have hn : radius h p.val.2 ≠ h := fun he => e.jh (he ▸ (show radius h p.val.2 ∈ J from hp))
  constructor <;> intro hz <;> exact hn (by simp [radius, offset, hz])

/-- Total representative of the map, with the default value outside
the strip never used by the partial homeomorphism. -/
def forward (p : Region a h I) : Region a k J := by
  classical
  by_cases hp : p ∈ e.strip
  · exact ⟨(p.val.1 + if side p.val.2 then 0 else e.step, changeRoot M a h k p.val.2),
      by simpa only [radius_change] using (show radius h p.val.2 ∈ J from hp),
      by simpa only [valid, scale, radius_change, polar_change] using p.property.2.1,
      by simpa only [polar_change] using p.property.2.2⟩
  · exact ⟨(0,0), by simpa [radius, offset] using e.jk, at_origin _ e.kp, by simp⟩

/-- Coordinate expression including the level change. -/
theorem forward_val (p : Region a h I) (hp : p ∈ e.strip) :
    (e.forward p).val =
    (p.val.1 + if side p.val.2 then 0 else e.step, changeRoot M a h k p.val.2) := by
  simp [forward, hp]

/-- The two intermediate strips identify exactly. -/
theorem maps {p : Region a h I} (hp : p ∈ e.strip) : e.forward p ∈ e.rev.strip := by
  change radius k (e.forward p).val.2 ∈ I
  rw [forward_val e p hp, radius_change]
  exact p.property.1

/-- Neither a coordinate nor a level is lost on a round trip. -/
theorem back {p : Region a h I} (hp : p ∈ e.strip) : e.rev.forward (e.forward p) = p := by
  apply Subtype.ext
  rw [e.rev.forward_val _ (e.maps hp), e.forward_val _ hp]
  simp only [side_change, roundtrip e.first e.second (e.nonzero p hp).2, rev]
  split <;> simp

/-- The transition is continuous on both open components. -/
theorem continuous_forward : ContinuousOn e.forward e.strip := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, tendsto_subtype_rng]
  have hv := (e.nonzero p hp).2
  have hx : ContinuousAt (fun z => changeRoot M a h k z) p.val.2 :=
    continuous_coords fun j => (analytic_change M a h k hv j).continuousAt
  have hc : ContinuousAt (fun z : Region a h I =>
      (z.val.1 + if side p.val.2 then 0 else e.step, changeRoot M a h k z.val.2)) p :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt.add continuousAt_const).prodMk_nhds
      (hx.comp (f := fun z : Region a h I => z.val.2) (continuous_snd.comp continuous_subtype_val).continuousAt)
  rw [e.forward_val p hp]
  refine hc.tendsto.congr' ?_
  filter_upwards [e.strip_open.mem_nhds hp,
    (continuous_snd.comp continuous_subtype_val).continuousAt (side_near hv)] with z hz hs
  change side z.val.2 = side p.val.2 at hs
  rw [e.forward_val z hz, hs]

/-- The two components of the intermediate region are glued by an
open partial homeomorphism, including their integer labelling. -/
def transition : OpenPartialHomeomorph (Region a h I) (Region a k J) where
  toFun := e.forward
  invFun := e.rev.forward
  source := e.strip
  target := e.rev.strip
  map_source' _ := e.maps
  map_target' _ := e.rev.maps
  left_inv' _ := e.back
  right_inv' p hp := by
    have h := e.rev.back hp
    rw [show e.rev.rev = e by simp [rev]] at h
    exact h
  open_source := e.strip_open
  open_target := e.rev.strip_open
  continuousOn_toFun := e.continuous_forward
  continuousOn_invFun := e.rev.continuous_forward

end Join

end PhyslibElectromagnetism.Curved.Kruskal
