/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.KerrNewman
public import PhyslibElectromagnetism.Curved.IngoingConnection
public import PhyslibElectromagnetism.Curved.IngoingStress
public import PhyslibElectromagnetism.Curved.HorizonGeometry
public import PhyslibElectromagnetism.Curved.ProjectiveAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Kerr–Newman electrovacuum across the horizons

The metric and electromagnetic two-form solve the same variational
equations on an open chart containing every regular root of Δ. The
Christoffel calculation also determines the non-affinity of the null
generator at a root, without assuming subextremality or a sign of Δ.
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


/-- Einstein's equation with the field from the regular gauge potential.
The proof covers all sixteen components even on a double root of Δ. -/
theorem einstein (M Q : ℝ) (hx : regular a x) (i j : Idx) :
    (chart M a Q).einsteinComp x i j = 8 * Real.pi *
      stress (metric M a Q x) (inverse M a Q x) (field (potential a Q) x) i j := by
  rw [einstein_eq_source hx, stress_eq M Q hx]

private theorem smooth_weight (a : ℝ) (x : SpaceTime 3) (n : ℕ) :
    ContDiffAt ℝ n (weight a) x :=
  ((contDiffAt_coord R₁ n x).pow 2).add (contDiffAt_const.mul ((contDiffAt_coord U₂ n x).pow 2))

/-- Every regular point has a C² metric neighbourhood and negative inverse
determinant as required by the variational calculation. -/
theorem chart_regular (hx : regular a x) : Gravity.Regular (chart M a Q) x := by
  refine ⟨nearby hx, ?_, ?_⟩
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
    simp only [chart_g, metric, frame]
    split_ifs
    all_goals first
      | exact contDiffAt_const
      | exact ((contDiffAt_const.mul hy).sub hd).div hs hx.1
      | exact ((contDiffAt_const.mul hy).mul (hb.sub hd)).div hs hx.1
      | exact (hy.mul ((hb.pow 2).sub ((contDiffAt_const.mul hd).mul hy))).div hs hx.1
      | exact contDiffAt_const.mul hy
      | exact hs.div hy hx.2
  · have he : (chart M a Q).ginvComp x = inverse M a Q x := funext fun i =>
      funext (chart_gi M a Q x i)
    rw [he, determinant M Q hx]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hx.1)

/-- The invariant coordinate density equals Σ everywhere on the chart. -/
theorem chart_volume (hx : regular a x) : Gravity.weight (chart M a Q) x = weight a x := by
  have he : (chart M a Q).ginvComp x = inverse M a Q x := funext fun i =>
    funext (chart_gi M a Q x i)
  unfold Gravity.weight measureFactor
  rw [he, determinant M Q hx, neg_div, neg_neg, one_div, Real.sqrt_inv,
    Real.sqrt_sq (volume (reference hx Q)).2.le, inv_inv]

/-- The regular metric and two-form define a patch for the coupled
action. The field is the same component function on the reference chart. -/
theorem patch (M a Q : ℝ) :
    Gravity.Patch (chart M a Q) (field (potential a Q)) {z | regular a z} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun _ hx => nearby hx,
    fun _ hx => chart_regular hx, ?_, fun z _ => field_skew _ z⟩
  exact fun i j => ((Rotating.patch 0 a Q).field i j).mono fun _ hx => reference hx Q

/-- Stationarity for arbitrary compactly supported smooth component tests
inside the entire regular set. -/
theorem stationary_potential (M a Q : ℝ) :
    stationary {z | regular a z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
  have h : RegularAction {z | regular a z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
    refine ⟨isOpen_iff_mem_nhds.mpr fun _ hx => nearby hx,
      (fun z i j => (symmetry M a Q z i j).2), field_skew _, fun z _ =>
        (smooth_weight a z 1).continuousAt.continuousWithinAt,
      ?_, fun j => by simp [continuousOn_const], fun i j _ hz =>
        (Rotating.smooth_flux (reference hz Q) i j).congr_of_eventuallyEq
          ((nearby hz).mono fun _ h => congrFun (congrFun (flux_eq M Q h) i) j)⟩
    intro i j z hz
    simpa only [chart_gi] using ((chart_regular (M := M) (Q := Q) hz).diff_inv i j).continuousAt.continuousWithinAt
  apply (stationary_iff h).mpr
  intro x hx j
  rw [(maxwell M Q hx).2 j, mul_zero]

/-- Both Maxwell equations and all Einstein equations at every regular
advanced point, with no assumption on Δ. -/
theorem einstein_maxwell (M Q : ℝ) (hx : regular a x) :
    closed (field (potential a Q)) x ∧
    (∀ j, divergence (flux (weight a) (inverse M a Q) (field (potential a Q))) x j = 0) ∧
    ∀ i j, (chart M a Q).einsteinComp x i j = 8 * Real.pi *
      stress (metric M a Q x) (inverse M a Q x) (field (potential a Q) x) i j :=
  ⟨(maxwell M Q hx).1, (maxwell M Q hx).2, einstein M Q hx⟩

/-- Both first variations vanish on the same chart. The first assertion
tests the coupled gravitational action in the metric and connection.
The second tests the Maxwell action in the potential. -/
theorem stationary_actions (M a Q : ℝ) :
    Gravity.stationary (chart M a Q) 0 (field (potential a Q)) {z | regular a z} ∧
    stationary {z | regular a z} (weight a) (inverse M a Q)
      (field (potential a Q)) (fun _ _ => 0) := by
  refine ⟨(Gravity.stationary_iff (patch M a Q) 0).mpr ?_, stationary_potential M a Q⟩
  intro z hz i j
  have hg : (chart M a Q).gComp z = metric M a Q z := funext fun k =>
    funext (chart_g M a Q z k)
  have hi : (chart M a Q).ginvComp z = inverse M a Q z := funext fun k =>
    funext (chart_gi M a Q z k)
  rw [zero_mul, add_zero, hg, hi]
  exact einstein M Q hz i j

open Gravity.Palatini in
/-- On the advanced patch all C¹ stationary connections are exactly
the projective shifts of the calculated Kerr–Newman connection. -/
theorem stationary_connections (M Q : ℝ) (Γ : Gravity.Connection)
    (hΓ : Smooth Γ {z | regular a z}) :
    Joint (chart M a Q) 0 (field (potential a Q)) Γ {z | regular a z} (fun _ => True) ↔
      ∀ y, regular a y → Γ y =
        project (chart M a Q).christoffel (freedom (chart M a Q) Γ) y := by
  rw [joint_iff (patch M a Q) hΓ]
  exact and_iff_right ((Gravity.stationary_iff (patch M a Q) 0).mp (stationary_actions M a Q).1)

open Gravity.Palatini in
/-- With torsion-free connections and tests, stationarity characterises
the Levi-Civita connection on the entire advanced patch. -/
theorem stationary_symmetric (M Q : ℝ) (Γ : Gravity.Connection)
    (hΓ : Smooth Γ {z | regular a z}) (hs : ∀ y, regular a y → TorsionFree (Γ y)) :
    Joint (chart M a Q) 0 (field (potential a Q)) Γ {z | regular a z} TorsionFree ↔
      ∀ y, regular a y → Γ y = (chart M a Q).christoffel y := by
  rw [joint_symmetric_iff (patch M a Q) hΓ 0 hs]
  exact and_iff_right ((Gravity.stationary_iff (patch M a Q) 0).mp (stationary_actions M a Q).1)

/-- At the outer horizon r = 4 of M = 3, a = Q = 2 there is a
nonzero mixed rψ component of the coupled equations. -/
theorem horizon_example (hr : x R₁ = 4) (hu : x U₂ = 0) :
    delta 3 2 2 (x R₁) = 0 ∧ regular 2 x ∧
    (chart 3 2 2).einsteinComp x R₁ P₃ = 1/32 ∧
    8 * Real.pi * stress (metric 3 2 2 x) (inverse 3 2 2 x)
      (field (potential 2 2) x) R₁ P₃ = 1/32 := by
  have h : regular 2 x := by norm_num [regular, weight, sigma, hr, hu]
  refine ⟨by norm_num [delta, hr], h, ?_⟩
  rw [einstein 3 2 h, stress_eq 3 2 h]
  norm_num [source, frame, weight, sigma, delta, hr, hu]

end PhyslibElectromagnetism.Curved.Ingoing
