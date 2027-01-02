/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullRegularity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exterior Schwarzschild metric in the null coordinates of the impulse

Coordinates are (u,v,θ,φ) with u and v measured from the source event
at tortoise position a. In these coordinates the Schwarzschild line
element is −f du dv + r² dΩ². The volume and raised field below use the
same coordinate tensor operations as the curved Maxwell action.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Chart
open GeneralRelativity.Metrics.Spherical Filter
open scoped SpaceTime Topology

local notation "U" => (Sum.inl 0 : Idx)
local notation "V" => (Sum.inr 0 : Idx)
local notation "P" => (Sum.inr 1 : Idx)
local notation "F" => (Sum.inr 2 : Idx)

/-- Tortoise coordinate of the observation point. -/
def distance (a : ℝ) (x : SpaceTime 3) := a + (x V - x U)/2

/-- Areal radius of the observation point. -/
def r (M a : ℝ) (x : SpaceTime 3) := areal M (distance a x)

/-- Schwarzschild metric function f. -/
def f (M a : ℝ) (x : SpaceTime 3) := (schwarzschild M).metricFn (r M a x)

/-- The two null coordinates are paired, while θ and φ are diagonal. -/
def other (i : Idx) := Equiv.swap U V i

/-- The single nonzero component in each row of the metric. -/
def entry (M a : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = P then r M a x ^ 2 else
    if i = F then r M a x ^ 2 * Real.sin (x P) ^ 2 else -f M a x / 2

/-- Covariant metric in double-null coordinates. -/
def metric (M a : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  if other i = j then entry M a x i else 0

/-- Contravariant metric in the same coordinates. -/
def inverse (M a : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  if other i = j then (entry M a x i)⁻¹ else 0

/-- Oriented volume density, used where sin θ is positive. -/
def volume (M a : ℝ) (x : SpaceTime 3) := f M a x / 2 * r M a x ^ 2 * Real.sin (x P)

variable {M : ℝ} {x : SpaceTime 3}

/-- Null coordinates recover the original Schwarzschild radial quadratic
form with dt = (du+dv)/2 and dr = f (dv−du)/2. -/
theorem radial_metric (hM : 0 < M) (a : ℝ) (x : SpaceTime 3) (u v : ℝ) :
    let h := f M a x
    (-h)*((u+v)/2)^2 + h⁻¹*(h*(v-u)/2)^2 = -h*u*v := by
  have hp : 0 < f M a x := Multipole.exterior_lapse hM (areal_spec hM _).1
  dsimp only
  field_simp
  ring

/-- The areal radius and the exterior metric coefficient are positive. -/
theorem positive (hM : 0 < M) (a : ℝ) (x : SpaceTime 3) :
    0 < r M a x ∧ 0 < f M a x := by
  have hr : 2*M < r M a x := (areal_spec hM _).1
  exact ⟨by linarith, Multipole.exterior_lapse hM hr⟩

/-- The metric and inverse multiply to the identity on every
off-axis chart. -/
theorem inverse_eq (hM : 0 < M) (a : ℝ) (hs : 0 < Real.sin (x P)) (i j : Idx) :
    (∑ k, metric M a x i k * inverse M a x k j) = if i = j then 1 else 0 := by
  obtain ⟨hr,hf⟩ := positive hM a x
  have hn : entry M a x i ≠ 0 := by
    unfold entry
    split_ifs <;> simp [hr.ne', hf.ne', hs.ne']
  have he : entry M a x (other i) = entry M a x i := by
    fin_cases i <;> rfl
  rw [Finset.sum_eq_single (other i)]
  · simp only [metric, inverse, ite_true, he, show other (other i) = i from
      Equiv.swap_apply_self _ _ _]
    split <;> simp [hn]
  · intro k _ hk
    simp [metric, hk.symm]
  · simp

/-- The coordinate volume is the positive square root of the
negative determinant. -/
theorem volume_eq (hM : 0 < M) (a : ℝ) (hs : 0 < Real.sin (x P)) :
    volume M a x = Real.sqrt (-(Matrix.of (metric M a x)).det) := by
  obtain ⟨hr,hf⟩ := positive hM a x
  have e : Matrix.of (metric M a x) =
      (Matrix.diagonal (entry M a x)).submatrix id (Equiv.swap U V) := by
    ext i j
    simp only [Matrix.of_apply, metric, other, Matrix.submatrix_apply, Matrix.diagonal_apply, id_eq]
    exact if_congr ((Equiv.swap U V).eq_symm_apply).symm rfl rfl
  have hd : -(Matrix.of (metric M a x)).det = volume M a x ^ 2 := by
    rw [e, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : U ≠ V), Matrix.det_diagonal]
    simp [Fintype.prod_sum_type, Fin.prod_univ_succ, entry, volume]
    ring
  rw [hd, Real.sqrt_sq (by unfold volume; positivity)]

/-- Raising a two-form exchanges the null indices and divides by the
corresponding metric components. -/
theorem raised (M a : ℝ) (x : SpaceTime 3) (T : Tensor) (i j : Idx) :
    raise (inverse M a x) T i j =
      (entry M a x i)⁻¹ * (entry M a x j)⁻¹ * T (other i) (other j) := by
  simp [raise, inverse, ite_mul, mul_ite]

end PhyslibElectromagnetism.Curved.NullGreen.Chart
