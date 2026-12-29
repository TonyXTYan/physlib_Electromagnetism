/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Connection
public import PhyslibElectromagnetism.Curved.Action
public import PhyslibElectromagnetism.Curved.CoupledAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Kerr–Newman solves Einstein–Maxwell

In Boyer–Lindquist coordinates with u = cos θ, the potential
A = −Qr/Σ (dt − a(1−u²)dφ) determines the field. Contract the curvature
of the metric independently and compare every component with 8π times
the stress tensor. Use G = c = 1 and Gaussian charge. The result holds
where Σ, Δ and 1−u² are nonzero. There is no assumption on the sign of
Δ or on the ordering of the mass, spin and charge parameters.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Rotating

open SpaceTime GeneralRelativity
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}

private theorem smooth_weight (a : ℝ) (x : SpaceTime 3) (n : ℕ) :
    ContDiffAt ℝ n (weight a) x :=
  ((contDiffAt_coord R₁ n x).pow 2).add (contDiffAt_const.mul ((contDiffAt_coord U₂ n x).pow 2))

/-- Every regular point has a C² metric neighbourhood and negative inverse
determinant as required by the variational calculation. -/
theorem chart_regular (hx : regular M a Q x) : Gravity.Regular (chart M a Q) x := by
  refine ⟨regular_nhds hx, ?_, ?_⟩
  · intro i j
    have hr := contDiffAt_coord R₁ 2 x
    have hu := contDiffAt_coord U₂ 2 x
    have hs := smooth_weight a x 2
    have hb : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => z R₁ ^ 2 + a^2) x :=
      (hr.pow 2).add contDiffAt_const
    have hd : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => delta M a Q (z R₁)) x :=
      (hb.sub (contDiffAt_const.mul hr)).add contDiffAt_const
    have hy : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => 1 - z U₂ ^ 2) x :=
      contDiffAt_const.sub (hu.pow 2)
    simp only [chart_g, metric, block]
    split_ifs
    all_goals first
      | exact contDiffAt_const
      | exact ((contDiffAt_const.mul hy).sub hd).div hs hx.1
      | exact ((contDiffAt_const.mul hy).mul (hb.sub hd)).div hs hx.1
      | exact (hy.mul ((hb.pow 2).sub ((contDiffAt_const.mul hd).mul hy))).div hs hx.1
      | exact hs.div hd hx.2.1
      | exact hs.div hy hx.2.2
  · have he : (chart M a Q).ginvComp x = inverse M a Q x := funext fun i =>
      funext (chart_gi M a Q x i)
    rw [he, (volume hx).1]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hx.1)

/-- The invariant coordinate density equals Σ everywhere on the chart. -/
theorem chart_volume (hx : regular M a Q x) : Gravity.weight (chart M a Q) x = weight a x := by
  have he : (chart M a Q).ginvComp x = inverse M a Q x := funext fun i =>
    funext (chart_gi M a Q x i)
  unfold Gravity.weight measureFactor
  rw [he, (volume hx).1, neg_div, neg_neg, one_div, Real.sqrt_inv,
    Real.sqrt_sq (volume hx).2.le, inv_inv]

/-- First-order regularity of the electromagnetic density on the cosine chart. -/
theorem smooth_flux (hx : regular M a Q x) (i j : Idx) :
    ContDiffAt ℝ 1 (fun z => flux (weight a) (inverse M a Q) (field (potential a Q)) z i j) x := by
  have hr := contDiffAt_coord R₁ 1 x
  have hu := contDiffAt_coord U₂ 1 x
  have hs := (smooth_weight a x 1).pow 2
  have hf : ContDiffAt ℝ 1 (fun z : SpaceTime 3 => electric a Q (z R₁) (z U₂)) x :=
    (contDiffAt_const.mul ((hr.pow 2).sub (contDiffAt_const.mul (hu.pow 2)))).div hs
      (pow_ne_zero 2 hx.1)
  have hb : ContDiffAt ℝ 1 (fun z : SpaceTime 3 => magnetic a Q (z R₁) (z U₂)) x :=
    ((contDiffAt_const.mul hr).mul hu).div hs (pow_ne_zero 2 hx.1)
  let H (z : SpaceTime 3) :=
    let f := electric a Q (z R₁) (z U₂)
    let b := magnetic a Q (z R₁) (z U₂)
    mixed (-(z R₁ ^ 2+a^2)*f) (-a*(1-z U₂ ^ 2)*b) (-a*f) (-b) i j
  have he (p q : Idx) : ContDiffAt ℝ 1 (fun z : SpaceTime 3 =>
      entries (-(z R₁ ^ 2+a^2)*electric a Q (z R₁) (z U₂))
        (-a*(1-z U₂ ^ 2)*magnetic a Q (z R₁) (z U₂))
        (-a*electric a Q (z R₁) (z U₂)) (-magnetic a Q (z R₁) (z U₂)) p q) x := by
    unfold entries
    split_ifs
    all_goals first
      | exact contDiffAt_const
      | exact (((hr.pow 2).add contDiffAt_const).neg).mul hf
      | exact (contDiffAt_const.mul (contDiffAt_const.sub (hu.pow 2))).mul hb
      | exact contDiffAt_const.mul hf
      | exact hb.neg
  have hH : ContDiffAt ℝ 1 H x := (he i j).sub (he j i)
  exact hH.congr_of_eventuallyEq ((regular_nhds hx).mono fun z hz =>
    congrFun (congrFun (density hz) i) j)

/-- Stationarity for arbitrary compactly supported smooth component tests
inside the entire regular set. -/
theorem stationary_potential (M a Q : ℝ) :
    stationary {z | regular M a Q z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
  have h : RegularAction {z | regular M a Q z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
    refine ⟨isOpen_iff_mem_nhds.mpr fun _ hx => regular_nhds hx,
      inverse_symm M a Q, field_skew _, fun z _ => (smooth_weight a z 1).continuousAt.continuousWithinAt,
      ?_, fun j => by simp [continuousOn_const], fun i j _ hz => smooth_flux hz i j⟩
    intro i j z hz
    simpa only [chart_gi] using ((chart_regular hz).diff_inv i j).continuousAt.continuousWithinAt
  apply (stationary_iff h).mpr
  intro x hx j
  rw [(maxwell hx).2 j, mul_zero]

/-- Source-free Kerr–Newman on the regular chart. All variations of A
are supported in the chart and need not respect either Killing symmetry.
No continuation through Δ = 0 or source at Σ = 0 is assumed. -/
theorem einstein_maxwell (M a Q : ℝ) :
    stationary {z | regular M a Q z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) ∧
    ∀ x, regular M a Q x →
      closed (field (potential a Q)) x ∧
      (∀ j, divergence (flux (weight a) (inverse M a Q) (field (potential a Q))) x j = 0) ∧
      ∀ i j, (chart M a Q).einsteinComp x i j =
        8 * Real.pi * stress (metric M a Q x) (inverse M a Q x)
          (field (potential a Q) x) i j :=
  ⟨stationary_potential M a Q, fun _ hx => ⟨(maxwell hx).1, (maxwell hx).2, einstein hx⟩⟩


/-- The electromagnetic two-form is continuous on the full regular set,
including its disconnected components. -/
theorem patch (M a Q : ℝ) :
    Gravity.Patch (chart M a Q) (field (potential a Q)) {z | regular M a Q z} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun _ hx => regular_nhds hx,
    fun _ hx => chart_regular hx, ?_, fun z _ => field_skew _ z⟩
  intro i j z hz
  change regular M a Q z at hz
  have hr := (differentiableAt_coord R₁ z).continuousAt
  have hu := (differentiableAt_coord U₂ z).continuousAt
  have hs := (smooth_weight a z 1).continuousAt.pow 2
  have hf : ContinuousAt (fun w : SpaceTime 3 => electric a Q (w R₁) (w U₂)) z :=
    (continuousAt_const.mul ((hr.pow 2).sub (continuousAt_const.mul (hu.pow 2)))).div hs
      (pow_ne_zero 2 hz.1)
  have hb : ContinuousAt (fun w : SpaceTime 3 => magnetic a Q (w R₁) (w U₂)) z :=
    ((continuousAt_const.mul hr).mul hu).div hs (pow_ne_zero 2 hz.1)
  have he (p q : Idx) : ContinuousAt (fun w : SpaceTime 3 =>
      entries (electric a Q (w R₁) (w U₂)) (a*magnetic a Q (w R₁) (w U₂))
        (-a*(1-w U₂ ^ 2)*electric a Q (w R₁) (w U₂))
        (-(w R₁ ^ 2+a^2)*magnetic a Q (w R₁) (w U₂)) p q) z := by
    unfold entries
    split_ifs
    all_goals first
      | exact continuousAt_const
      | exact hf
      | exact continuousAt_const.mul hb
      | exact (continuousAt_const.mul (continuousAt_const.sub (hu.pow 2))).mul hf
      | exact ((hr.pow 2).add continuousAt_const).neg.mul hb
  exact (((he i j).sub (he j i)).congr ((regular_nhds hz).mono fun w hw =>
    (congrFun (congrFun (field_eq Q hw.1) i) j).symm)).continuousWithinAt

/-- All real parameter triples have regular points. This witness is
equatorial and has Δ > 0. -/
theorem inhabited (M a Q : ℝ) : ∃ z, regular M a Q z := by
  let r := 2 * |M| + 1
  let z : SpaceTime 3 := ⟨fun i => if i = R₁ then r else 0⟩
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < delta M a Q r := by
    have h : 0 < r - 2 * M := by unfold r; linarith [le_abs_self M]
    rw [show delta M a Q r = r * (r - 2*M) + a^2 + Q^2 by unfold delta; ring]
    positivity
  refine ⟨z, ?_⟩
  simpa [regular, weight, sigma, z] using And.intro hr.ne' hd.ne'

/-- The Kerr vacuum for arbitrary spin is the uncharged case of the same
curvature computation. Every Ricci component vanishes on the chart. -/
theorem kerr_vacuum (hx : regular M a 0 x) (i j : Idx) :
    (chart M a 0).ricciComp x i j = 0 := by
  rw [ricci hx]
  simp [ricciTarget, block]

/-- An explicit mixed component between the two horizons. At M = 2,
a = Q = 1, r = 2 and u = 0, both sides of Einstein's equation have a
nonzero tφ component. -/
theorem rotating_example (hx : x R₁ = 2) (hu : x U₂ = 0) :
    (chart 2 1 1).einsteinComp x T₀ P₃ = -3/64 ∧
    8 * Real.pi * stress (metric 2 1 1 x) (inverse 2 1 1 x)
      (field (potential 1 1) x) T₀ P₃ = -3/64 := by
  have h : regular 2 1 1 x := by norm_num [regular, weight, sigma, delta, hx, hu]
  rw [einstein h, stress_eq h]
  norm_num [ricciTarget, block, weight, sigma, delta, hx, hu]

/-- Both first variations vanish on the same chart. The first assertion
tests the coupled gravitational action in the metric and connection.
The second tests the Maxwell action in the potential. -/
theorem stationary_actions (M a Q : ℝ) :
    Gravity.stationary (chart M a Q) 0 (field (potential a Q)) {z | regular M a Q z} ∧
    stationary {z | regular M a Q z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
  refine ⟨(Gravity.stationary_iff (patch M a Q) 0).mpr ?_, stationary_potential M a Q⟩
  intro z hz i j
  have hg : (chart M a Q).gComp z = metric M a Q z := funext fun k =>
    funext (chart_g M a Q z k)
  have hi : (chart M a Q).ginvComp z = inverse M a Q z := funext fun k =>
    funext (chart_gi M a Q z k)
  rw [zero_mul, add_zero, hg, hi]
  exact einstein hz i j

end PhyslibElectromagnetism.Curved.Rotating
