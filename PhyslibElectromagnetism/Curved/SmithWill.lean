/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CopsonMaxwell
public import PhyslibElectromagnetism.Curved.CopsonCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The Smith–Will electrostatic self-force

A test charge q is held at Schwarzschild radius b > 2M on the polar
axis of a neutral hole of mass M > 0. In Gaussian units with G = c = 1,
let the two sample points approach the particle from opposite sides
at equal increments of areal radius. At each sample take the regular
polar limit of the local static observer's radial force. The singular
terms in this average cancel. The remaining force is outward and equals
the force of the homogeneous correction selected by Gauss' law.

This is a specified static point-splitting prescription. It requires
neither a prescribed value at the source nor motion of the hole.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson
open GeneralRelativity.Metrics.Spherical Filter
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)
local notation "F₃" => (Sum.inr 2 : Idx)

variable {M b r q c : ℝ}

/-- The measured radial force in the local static orthonormal frame.
The radial basis vector is √f ∂ᵣ and the observer has uᵗ = 1/√f. -/
def localForce (M b q c r θ : ℝ) : ℝ :=
  let x : SpaceTime 3 := ⟨fun i => if i = R₁ then r else if i = P₂ then θ else 0⟩
  let α := Real.sqrt ((schwarzschild M).metricFn r)
  q * α * field (potential M b q c) x R₁ T₀ * α⁻¹

/-- Static observers measure q Fᵣₜ. Time dilation cancels the conversion
of the radial covector component into physical units. -/
theorem local_eq (q c θ : ℝ) (hm : 0 < M) (hb : 2*M < b)
    (hr : 2*M < r) (hs : r ≠ b) :
    localForce M b q c r θ = q * (radial M b q c r (Real.cos θ) / r^2) := by
  let x : SpaceTime 3 := ⟨fun i => if i = R₁ then r else if i = P₂ then θ else 0⟩
  have hd : 0 < square M b (radius x) (Real.cos (polar x)) :=
    positive hm hb hr (Real.cos_le_one _) (Or.inl hs)
  have hn : r ≠ 0 := by linarith
  have hp : 0 < (schwarzschild M).metricFn r :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < r)).mpr hr)
  have ha := (Real.sqrt_pos.mpr hp).ne'
  change q * _ * field (potential M b q c) x R₁ T₀ * _ = _
  rw [field_eq (x := x) q c hn hd]
  simp [electric, radius, polar, x]
  field_simp

/-- The force on the source axis is the one-sided angular limit of
the off-axis field whenever the radius differs from b. -/
theorem axis_limit (q c : ℝ) (hm : 0 < M) (hb : 2*M < b)
    (hr : 2*M < r) (hs : r ≠ b) :
    Tendsto (localForce M b q c r) (𝓝[>] 0) (𝓝 (localForce M b q c r 0)) := by
  have h : 0 < square M b r (Real.cos 0) := positive hm hb hr (Real.cos_le_one _) (Or.inl hs)
  have he : localForce M b q c r =
      fun θ => q * (radial M b q c r (Real.cos θ) / r^2) :=
    funext fun θ => local_eq q c θ hm hb hr hs
  rw [he]
  have e : ContinuousAt (fun θ => radial M b q c r (Real.cos θ)) 0 :=
    (continuous_radial q c h).comp Real.continuous_cos.continuousAt
  exact (continuousAt_const.mul (e.div_const _)).continuousWithinAt

private theorem on_axis (q c : ℝ) (hm : 0 < M) (hb : 2*M < b)
    (hr : 2*M < r) (hs : r ≠ b) :
    localForce M b q c r 0 = q^2/b * (c/r^2 + (r-b)/|r-b| *
      ((b-2*M)/(r-b)^2 + M/r^2)) := by
  rw [local_eq q c 0 hm hb hr hs, Real.cos_zero]
  unfold radial kernel N
  rw [axis]
  have hb' : b ≠ 0 := by linarith
  have hr' : r ≠ 0 := by linarith
  have h : r-b ≠ 0 := sub_ne_zero.mpr hs
  have h' : |r-b| ≠ 0 := abs_ne_zero.mpr h
  field_simp
  rw [sq_abs]
  ring

/-- Symmetric average of the two physical forces at radii b ± s.
At positive resolution neither sample is taken at the source. -/
def average (M b q c s : ℝ) :=
  (localForce M b q c (b+s) 0 + localForce M b q c (b-s) 0) / 2

/-- The two inverse-square divergences cancel identically, before
the limit in the radial coordinate is taken. -/
theorem cancel (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) {s : ℝ}
    (hs : 0 < s) (ht : s < b-2*M) :
    average M b q c s = q^2/b * ((c+M)/(b+s)^2 + (c-M)/(b-s)^2) / 2 := by
  unfold average
  rw [on_axis q c hm hb (by linarith) (by linarith),
    on_axis q c hm hb (by linarith) (by linarith)]
  rw [show b+s-b = s by ring, show b-s-b = -s by ring,
    abs_neg, abs_of_pos hs, neg_sq, neg_div, div_self hs.ne']
  ring

/-- Radial finite part with arbitrary background charge. The value is
fixed by the homogeneous mode even though the raw fields diverge. -/
theorem finite_part (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) :
    Tendsto (average M b q c) (𝓝[>] 0) (𝓝 (q^2*c / b^3)) := by
  have hn : b ≠ 0 := by linarith
  let F (s : ℝ) := q^2/b * ((c+M)/(b+s)^2 + (c-M)/(b-s)^2) / 2
  have hc : ContinuousAt F 0 := by
    unfold F
    exact (continuousAt_const.mul
      ((continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
        (by simp [hn])).add
       (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (by simp [hn])))).div_const _
  have he : F 0 = q^2*c / b^3 := by
    simp only [F, add_zero, sub_zero]
    field_simp
    ring
  rw [← he]
  refine (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hb))] with s hs ht
  exact (cancel q c hm hb hs ht).symm

/-- A neutral black hole selects the Smith–Will value q²M/b³.
The hypothesis on c is an inner flux, not a prescribed force. -/
theorem smith_will (hm : 0 < M) (hb : 2*M < b) (hq : q ≠ 0)
    (hr : 2*M < r) (hs : r < b) (h : enclosed M b q c r = 0) :
    Tendsto (average M b q c) (𝓝[>] 0) (𝓝 (q^2*M / b^3)) ∧ 0 < q^2*M / b^3 := by
  have hc := (neutral_iff hm hb hq hr hs (show b < b+1 by linarith)).1.mp h
  rw [hc]
  have ha : 0 < b := by linarith
  exact ⟨finite_part q M hm hb, by positivity⟩

/-- The potential left after removing the Copson singular mode has a
direction-independent coincident limit qM/b². No value at coincidence
is required. -/
theorem regular_potential (q : ℝ) (hm : 0 < M) (hb : 2*M < b) :
    Tendsto (fun y : ℝ × ℝ => scalar M b q M y.1 y.2 - scalar M b q 0 y.1 y.2)
      (𝓝[≠] (b,1)) (𝓝 (q*M/b^2)) := by
  have hn : b ≠ 0 := by linarith
  have h : ContinuousAt (fun y : ℝ × ℝ => q/b * (M/y.1)) (b,1) :=
    continuousAt_const.mul (continuousAt_const.div continuous_fst.continuousAt hn)
  have he : q*M/b^2 = q/b * (M/b) := by ring
  rw [he]
  refine (h.continuousWithinAt (s := {(b,1)}ᶜ)).tendsto.congr (fun y => ?_)
  unfold scalar
  ring

/-- Electrostatic energy at infinity, half the charge times the regular
potential. The factor one half accounts for building up the source. -/
def selfEnergy (M q b : ℝ) := q/2 * (q*M/b^2)

/-- The derivative of the coincident regular energy agrees with the
negative of the independently computed point-splitting force. -/
theorem work (q : ℝ) (hm : 0 < M) (hb : 2*M < b) :
    HasDerivAt (selfEnergy M q) (-(q^2*M/b^3)) b ∧
    Tendsto (average M b q M) (𝓝[>] 0) (𝓝 (-deriv (selfEnergy M q) b)) := by
  have hn : b ≠ 0 := by linarith
  have hd : HasDerivAt (selfEnergy M q) (-(q^2*M/b^3)) b := by
    apply (((hasDerivAt_const b (q*M)).fun_div ((hasDerivAt_id' b).fun_pow 2)
      (pow_ne_zero 2 hn)).const_mul (q/2)).congr_deriv
    norm_num
    field_simp
  rw [hd.deriv, neg_neg]
  exact ⟨hd, finite_part q M hm hb⟩

end PhyslibElectromagnetism.Curved.Copson
