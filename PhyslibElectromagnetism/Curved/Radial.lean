/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Variation
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Coulomb field on a curved spherical chart

For any lapse profile f in Physlib's static spherical ansatz, the product
gₜₜ gᵣᵣ is −1. The raised radial field and the volume density thus lose
all dependence on f. The time component of the potential follows the
a = 0 limit of EMKit's Kerr–Newman field. Coordinates are (t,r,θ,φ).
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Radial
open SpaceTime GeneralRelativity.Metrics.Spherical
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)

/-- Static electric potential A = −Q/r dt. All field statements exclude r = 0. -/
def potential (Q : ℝ) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = T₀ then -Q / radius x else 0

/-- A radial antisymmetric array specified by its rt entry. -/
def radial (E : ℝ) (i j : Idx) : ℝ :=
  (if i = R₁ ∧ j = T₀ then E else 0) - (if j = R₁ ∧ i = T₀ then E else 0)

/-- Positive metric volume factor on each regular spherical chart. -/
def weight (x : SpaceTime 3) : ℝ := radius x ^ 2 * |Real.sin (polar x)|

variable {S : StaticSphericalMetric} {x : SpaceTime 3}

/-- The spherical volume factor is computed from the covariant metric,
including where the time and radial coordinates exchange causal roles. -/
theorem volume (hx : x ∈ regular S) :
    weight x = Real.sqrt (-(Matrix.of (gComp S x)).det) := by
  have h : Matrix.of (gComp S x) = Matrix.diagonal (fun i => gComp S x i i) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  rw [h, Matrix.det_diagonal]
  have hdet : -(∏ i : Idx, gComp S x i i) = weight x ^ 2 := by
    simp [Fintype.prod_sum_type, Fin.prod_univ_succ, weight, mul_pow, sq_abs]
    field_simp [hx.2.1]
  rw [hdet, Real.sqrt_sq (by unfold weight; positivity)]

/-- The C² potential yields the homogeneous equations throughout r ≠ 0. -/
theorem homogeneous (Q : ℝ) (hr : radius x ≠ 0) : closed (field (potential Q)) x := by
  apply bianchi
  intro i
  by_cases hi : i = T₀
  · simp only [potential, hi, ite_true]
    exact contDiffAt_const.div (Lorentz.Vector.coordCLM R₁).contDiff.contDiffAt hr
  · simp [potential, hi, contDiffAt_const]

/-- Differentiation of the potential gives the signed Coulomb field
Fᵣₜ = Q/r² wherever r ≠ 0. -/
theorem coulomb (Q : ℝ) (hr : radius x ≠ 0) :
    field (potential Q) x = radial (Q / radius x ^ 2) := by
  have hd : HasDerivAt (fun r : ℝ => -Q / r) (Q / radius x ^ 2) (radius x) := by
    simpa [Pi.div_def] using (hasDerivAt_const (radius x) (-Q)).div (hasDerivAt_id' (radius x)) hr
  have h (i j : Idx) : ∂_ i (fun y => potential Q y j) x =
      if i = R₁ ∧ j = T₀ then Q / radius x ^ 2 else 0 := by
    by_cases hj : j = T₀
    · simp only [potential, hj, ite_true, and_true]
      simpa [mul_ite, radius] using
        deriv_comp_coord (fun r : ℝ => -Q / r) _ R₁ x hd i
    · simp [potential, hj, deriv_const_at]
  funext i j
  exact congrArg₂ (· - ·) (h i j) (h j i)

private theorem diag_raise (F : Tensor) (i j : Idx) :
    raise (ginvComp S x) F i j = ginvComp S x i i * ginvComp S x j j * F i j := by
  unfold raise
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · intro k _ hk
    rw [ginvComp_off S x hk.symm, mul_zero, zero_mul]
  · simp
  · intro k _ hk
    simp [ginvComp_off S x hk.symm]
  · simp

/-- Both raised indices contribute a single minus sign independently
of the lapse on the regular chart. -/
theorem raised (E : ℝ) (hx : x ∈ regular S) :
    raise (ginvComp S x) (radial E) = radial (-E) := by
  funext i j
  rw [diag_raise]
  by_cases h : i = R₁ ∧ j = T₀
  · obtain ⟨rfl,rfl⟩ := h
    simp [radial, hx.2.1]
  by_cases k : j = R₁ ∧ i = T₀
  · obtain ⟨rfl,rfl⟩ := k
    simp [radial, hx.2.1]
  simp [radial, h, k]

/-- The radial electric flux density is independent of radius and lapse. -/
theorem density (Q : ℝ) (hx : x ∈ regular S) :
    flux weight (ginvComp S) (field (potential Q)) x =
      radial (-Q * |Real.sin (polar x)|) := by
  funext i j
  unfold flux
  rw [coulomb Q hx.1, raised _ hx]
  unfold weight radial
  split_ifs <;> field_simp [hx.1] <;> ring

/-- Both source-free Maxwell equations on any regular chart of the
static spherical ansatz with lapse continuous at the given radius. -/
theorem maxwell (Q : ℝ) (hx : x ∈ regular S) (hf : ContinuousAt S.metricFn (radius x)) :
    closed (field (potential Q)) x ∧
    ∀ j, divergence (flux weight (ginvComp S) (field (potential Q))) x j = 0 := by
  refine ⟨homogeneous Q hx.1, fun j => Finset.sum_eq_zero fun i _ => ?_⟩
  have he : (fun y => flux weight (ginvComp S) (field (potential Q)) y i j) =ᶠ[𝓝 x]
      (fun y => radial (-Q * |Real.sin (polar y)|) i j) :=
    (eventually_regular S hx hf).mono fun y hy => by simp only [density Q hy]
  have hd : DifferentiableAt ℝ (fun s => -Q * |Real.sin s|) (polar x) :=
    (Real.differentiableAt_sin.abs hx.2.2).const_mul _
  have hv (k : Idx) (hk : k ≠ P₂) :
      ∂_ k (fun y => -Q * |Real.sin (polar y)|) x = 0 := by
    simpa [hk, polar] using deriv_comp_coord _ _ P₂ x hd.hasDerivAt k
  rw [deriv_congr_nhds i he]
  by_cases h : i = R₁ ∧ j = T₀
  · obtain ⟨rfl,rfl⟩ := h
    simpa [radial] using hv R₁ (by decide)
  by_cases k : j = R₁ ∧ i = T₀
  · obtain ⟨rfl,rfl⟩ := k
    simp only [radial, Sum.inl_ne_inr, false_and, ite_false, and_self, ite_true, zero_sub]
    rw [deriv_neg_at, hv T₀ (by decide), neg_zero]
  simp [radial, h, k, deriv_const_at]

end PhyslibElectromagnetism.Curved.Radial
