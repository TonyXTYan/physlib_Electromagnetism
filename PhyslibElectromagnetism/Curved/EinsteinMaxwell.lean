/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Radial
public import PhyslibElectromagnetism.Curved.Action
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ReissnerNordstromDeSitter
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reissner–Nordström solves Einstein–Maxwell

Physlib computes the Einstein tensor of a static spherical chart from
its metric. Here we compute the source independently from dA using the
same Gaussian stress convention as GRKit's electrovacuum test and EMKit.
The equations hold on the complete regular coordinate domain, including
its disconnected components. They make no assertion about singular
sources at the origin or about a continuation through chart horizons.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Radial
open SpaceTime GeneralRelativity.Metrics.Spherical
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)
variable {S : StaticSphericalMetric} {x : SpaceTime 3}

/-- The invariant is −2E² even in a regular region with negative lapse. -/
theorem square (E : ℝ) (hx : x ∈ regular S) :
    invariant (ginvComp S x) (radial E) = -2 * E ^ 2 := by
  unfold invariant
  rw [raised E hx]
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, radial]
  ring

private theorem term (E : ℝ) (i j : Idx) :
    (∑ a, ∑ b, radial E i a * ginvComp S x a b * radial E j b) =
    ∑ a, radial E i a * ginvComp S x a a * radial E j a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_eq_single a (fun b _ hb => by simp [ginvComp_off S x hb.symm])
    (by simp)

/-- All sixteen stress components from the two-form. The radial pressure
is the negative of the energy density, while both transverse pressures
are positive. -/
theorem stress_radial (E : ℝ) (hx : x ∈ regular S) (i j : Idx) :
    8 * Real.pi * stress (gComp S x) (ginvComp S x) (radial E) i j =
    (if i = T₀ ∨ i = R₁ then -(E ^ 2) else E ^ 2) * gComp S x i j := by
  unfold stress
  rw [square E hx, term]
  have hp := Real.pi_ne_zero
  by_cases hij : i = j
  · subst j
    rcases i with t | i
    · fin_cases t
      simp [radial]
      field_simp
      ring
    · fin_cases i <;> simp [radial] <;>
        field_simp <;> ring
  rw [gComp_off S x hij]
  have hz (a : Idx) : radial E i a * ginvComp S x a a * radial E j a = 0 := by
    unfold radial
    split_ifs <;> simp_all
  simp [hz]

private theorem regular_action (Q : ℝ)
    (hf : ∀ r, r ≠ 0 → ContinuousAt S.metricFn r) :
    RegularAction (regular S) weight (ginvComp S) (field (potential Q)) (fun _ _ => 0) := by
  have hr : Continuous radius := (Lorentz.Vector.coordCLM R₁).continuous
  have hp : Continuous polar := (Lorentz.Vector.coordCLM P₂).continuous
  constructor
  · exact isOpen_iff_mem_nhds.mpr fun _ hx => eventually_regular S hx (hf _ hx.1)
  · intro x i j
    by_cases hij : i = j
    · rw [hij]
    · rw [ginvComp_off _ _ hij, ginvComp_off _ _ (Ne.symm hij)]
  · exact field_skew _
  · exact ((hr.pow 2).mul (Real.continuous_sin.comp hp).abs).continuousOn
  · intro i j x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hij : i = j
    · subst j
      have hfx : ContinuousAt (fun y => S.metricFn (radius y)) x :=
        (hf _ hx.1).comp hr.continuousAt
      rcases i with t | i
      · simp only [ginvComp_tt]
        exact (hfx.inv₀ hx.2.1).neg
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by decide +revert) with rfl | rfl | rfl
      · simpa using hfx
      · simp only [ginvComp_thetatheta]
        exact (hr.pow 2).continuousAt.inv₀ (pow_ne_zero 2 hx.1)
      · simp only [ginvComp_phiphi]
        exact ((hr.pow 2).mul ((Real.continuous_sin.comp hp).pow 2)).continuousAt.inv₀
          (mul_ne_zero (pow_ne_zero 2 hx.1) (pow_ne_zero 2 hx.2.2))
    · simp [ginvComp_off S _ hij, continuousAt_const]
  · intro j
    simp [continuousOn_const]
  · intro i j x hx
    have hd : ContDiffAt ℝ 1 (fun y => -Q * |Real.sin (polar y)|) x :=
      contDiffAt_const.mul (((Lorentz.Vector.coordCLM P₂).contDiff.contDiffAt.sin).abs hx.2.2)
    have he : (fun y => flux weight (ginvComp S) (field (potential Q)) y i j) =ᶠ[𝓝 x]
        (fun y => radial (-Q * |Real.sin (polar y)|) i j) :=
      (eventually_regular S hx (hf _ hx.1)).mono fun y hy => by simp only [density Q hy]
    apply ContDiffAt.congr_of_eventuallyEq _ he
    unfold radial
    apply ContDiffAt.sub
    · split <;> first | exact hd | exact contDiffAt_const
    · split <;> first | exact hd | exact contDiffAt_const

/-- The Coulomb potential is stationary for compactly supported variations
on the regular set of any such spherical metric with continuous lapse
away from the origin. The proof includes the integration by parts. -/
theorem stationary_coulomb (Q : ℝ) (hf : ∀ r, r ≠ 0 → ContinuousAt S.metricFn r) :
    stationary (regular S) weight (ginvComp S) (field (potential Q)) (fun _ _ => 0) := by
  apply (stationary_iff (regular_action Q hf)).mpr
  intro x hx j
  rw [(maxwell Q hx (hf _ hx.1)).2 j, mul_zero]

/-- Einstein–Maxwell on a regular static spherical chart in geometric
units. The independent tensors here are Physlib's curvature and the
Maxwell stress of the indicated potential. -/
def electrovac (S : StaticSphericalMetric) (A : SpaceTime 3 → Form) (Λ : ℝ) : Prop :=
  stationary (regular S) weight (ginvComp S) (field A) (fun _ _ => 0) ∧
  ∀ x ∈ regular S, closed (field A) x ∧
    (∀ j, divergence (flux weight (ginvComp S) (field A)) x j = 0) ∧
    ∀ i j, (toCoordinateMetric S).einsteinComp x i j + Λ * gComp S x i j =
      8 * Real.pi * stress (gComp S x) (ginvComp S x) (field A x) i j

/-- For arbitrary mass, charge and cosmological constant, A = −Q/r dt and
f = 1 − 2M/r + Q²/r² − Λr²/3 solve all the Einstein–Maxwell equations at
r ≠ 0, f ≠ 0, sin θ ≠ 0. No symmetry is imposed on the test variations. -/
theorem einstein_maxwell_lambda (M Q Λ : ℝ) :
    electrovac (reissnerNordstromDeSitter M Q Λ) (potential Q) Λ := by
  let S := reissnerNordstromDeSitter M Q Λ
  have hf : ∀ r, r ≠ 0 → ContinuousAt S.metricFn r :=
    fun _ hr => (reissnerNordstromDeSitter_differentiableAt M Q Λ hr).continuousAt
  refine ⟨stationary_coulomb Q hf, fun x hx => ?_⟩
  have hm := maxwell Q hx (hf _ hx.1)
  refine ⟨hm.1, hm.2, fun i j => ?_⟩
  rw [coulomb Q hx.1, stress_radial _ hx, div_pow, ← pow_mul]
  by_cases hij : i = j
  · subst j
    rcases i with t | i
    · rw [Subsingleton.elim t 0]
      rw [reissnerNordstromDeSitter_einstein_tt M Q Λ x hx]
      simp
      ring
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by decide +revert) with rfl | rfl | rfl
      · rw [reissnerNordstromDeSitter_einstein_rr M Q Λ x hx]
        simp
        ring
      · rw [reissnerNordstromDeSitter_einstein_thetatheta M Q Λ x hx]
        simp
        ring
      · rw [reissnerNordstromDeSitter_einstein_phiphi M Q Λ x hx]
        simp
        ring
  rw [reissnerNordstromDeSitter_einsteinComp_eq_zero M Q Λ x hx hij,
    gComp_off _ _ hij, mul_zero, mul_zero, zero_add]

/-- Full source-free Reissner–Nordström solution on Physlib's regular
chart, for every M and Q. This includes the extremal case. -/
theorem einstein_maxwell (M Q : ℝ) :
    electrovac (reissnerNordstrom M Q) (potential Q) 0 := by
  have he : reissnerNordstromDeSitter M Q 0 = reissnerNordstrom M Q :=
    congrArg StaticSphericalMetric.mk (reissnerNordstromDeSitter_lambda_zero M Q)
  rw [← he]
  exact einstein_maxwell_lambda M Q 0

end PhyslibElectromagnetism.Curved.Radial
