/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.BianchiChart
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# From covariant fluid dynamics to proper-time balance

The actual volume density, comoving energy balance, Euler equations
and baryon continuity are evaluated with the gravitational chart.
The flow regularity needed for the metric follows from its ODE.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

open SpaceTime GeneralRelativity
open scoped SpaceTime

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Y₂" => (Sum.inr 1 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

variable {f : ℝ → State} {x v : State} {z : SpaceTime 3} {t γ : ℝ}

variable {a b : ℝ}

/-- Solutions of the evolution system acquire the two derivatives
needed for the metric, without a separate regularity hypothesis. -/
theorem twice (hf : ∀ s ∈ Ioo a b, Evolves γ f s) : ContDiffOn ℝ 2 f (Ioo a b) := by
  have hd : DifferentiableOn ℝ f (Ioo a b) :=
    fun s hs => (HasDerivAt.differentiableAt (hf s hs)).differentiableWithinAt
  have de : EqOn (_root_.deriv f) (rhs γ ∘ f) (Ioo a b) :=
    fun s hs => HasDerivAt.deriv (hf s hs)
  have h1 : ContDiffOn ℝ 1 f (Ioo a b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hd, fun h => by contradiction, contDiffOn_zero.mpr
      (((smooth γ).continuous.comp_continuousOn hd.continuousOn).congr de)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hd, fun h => by contradiction, ((smooth γ).comp_contDiffOn h1).congr de⟩

/-- Inverse determinant in terms of the physical coordinate volume. -/
theorem determinant (f : ℝ → State) (z : SpaceTime 3) :
    (Matrix.of ((chart f).ginvComp z)).det = -(volume (f (z T₀)) ^ 2)⁻¹ := by
  let x := f (z T₀)
  let d (i : Idx) := if i = T₀ then (-1 : ℝ)
    else if i = Z₃ then (x 1 ^ 2)⁻¹ else (x 0 ^ 2)⁻¹
  have e : Matrix.of ((chart f).ginvComp z) = Matrix.diagonal d := by
    ext i j
    simp [Matrix.diagonal_apply, chart_gi, inverse, diagonal, d, x]
  rw [e, Matrix.det_diagonal]
  simp [Fintype.prod_sum_type, Fin.prod_univ_succ, d, volume, x, mul_pow]
  ring

/-- The physical spacetime volume weight is exactly the comoving volume. -/
theorem weight (hp : Physical (f (z T₀))) :
    Gravity.weight (chart f) z = volume (f (z T₀)) := by
  have hv : 0 < volume (f (z T₀)) := mul_pos (sq_pos_of_pos hp.1) hp.2.1
  rw [Gravity.weight, measureFactor, determinant, neg_neg, Real.sqrt_inv, Real.sqrt_sq hv.le, inv_inv]

/-- A C² physical path supplies a regular chart for metric work and
the action principles. -/
theorem regular (hp : Physical (f (z T₀))) (h : ContDiffAt ℝ 2 f (z T₀)) :
    Gravity.Regular (chart f) z := by
  have hc : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => f (y T₀)) z :=
    h.fun_comp z (contDiffAt_coord T₀ 2 z)
  refine ⟨hc.continuousAt.preimage_mem_nhds (physical_open.mem_nhds hp), ?_, ?_⟩
  · intro i j
    simp only [chart_g, metric, diagonal]
    split_ifs
    all_goals first
      | exact contDiffAt_const
      | exact (contDiffAt_pi.mp hc 0).pow 2
      | exact (contDiffAt_pi.mp hc 1).pow 2
  · have hv : 0 < volume (f (z T₀)) := mul_pos (sq_pos_of_pos hp.1) hp.2.1
    rw [determinant]
    exact neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hv))

/-- Lift a homogeneous scalar quantity to spacetime. -/
def lift (f : ℝ → State) (q : State → ℝ) (y : SpaceTime 3) := q (f (y T₀))

/-- Comoving fluid velocity as a covector. -/
def comoving (_ : SpaceTime 3) := -Fluid.rest

/-- Raising the comoving velocity gives the time coordinate vector. -/
theorem velocity (f : ℝ → State) (z : SpaceTime 3) (i : Idx) :
    Magnetofluid.velocity (chart f) comoving z i = Fluid.rest i := by
  simp only [Magnetofluid.velocity, chart_gi, four]
  fin_cases i <;> simp [inverse, diagonal, comoving, Fluid.rest, Slice.time]

/-- Proper-time normalisation of the comoving clock. -/
theorem unit (f : ℝ → State) (z : SpaceTime 3) :
    (∑ i, Magnetofluid.velocity (chart f) comoving z i * comoving z i) = -1 := by
  rw [four]
  simp [velocity, comoving, Fluid.rest, Slice.time]

/-- Comoving derivatives of homogeneous scalars are ordinary time derivatives. -/
theorem along {q : State → ℝ} {r : ℝ} (h : HasDerivAt (fun s => q (f s)) r (z T₀)) :
    Magnetofluid.along (chart f) comoving (lift f q) z = r := by
  rw [Magnetofluid.along, four]
  simp only [velocity, Fluid.rest, Slice.time, ite_true, reduceCtorEq, ite_false,
    zero_mul, one_mul, add_zero]
  change ∂_ T₀ (fun y : SpaceTime 3 => q (f (y T₀))) z = r
  simpa only [ite_true, mul_one] using deriv_comp_coord _ _ T₀ z h T₀

/-- The covariant expansion is the sum of the three directional rates. -/
theorem expansion (hr : Gravity.Regular (chart f) z) (hk : Kinematic f (z T₀)) :
    Magnetofluid.expansion (chart f) comoving z = theta (f (z T₀)) := by
  have hp : Physical (f (z T₀)) := hr.mem
  rw [Magnetofluid.expansion, four]
  simp only [velocity, Fluid.rest, Slice.time, ite_true, reduceCtorEq, ite_false, mul_zero,
    mul_one, deriv_const_at, add_zero]
  rw [hr.weight_deriv, four]
  simp [christoffel hp hk, gamma, table, diagonal, theta]
  have hw := hr.positive.ne'
  field_simp
  ring

/-- Worldlines at fixed spatial coordinates are geodesics of this
metric. -/
theorem geodesic (hr : Gravity.Regular (chart f) z) (hk : Kinematic f (z T₀)) (j : Idx) :
    Magnetofluid.acceleration (chart f) comoving z j = 0 := by
  have hp : Physical (f (z T₀)) := hr.mem
  rw [Magnetofluid.acceleration_connection hr j]
  simp only [velocity, four, christoffel hp hk]
  fin_cases j <;> simp [comoving, gamma, table, diagonal, Fluid.rest, Slice.time, deriv_const_at]

/-- The rest-space pressure gradient and material acceleration vanish
for every homogeneous pressure law with a time derivative. -/
theorem euler (hr : Gravity.Regular (chart f) z) (hk : Kinematic f (z T₀))
    (dv : HasDerivAt f v (z T₀)) (γ : ℝ) (j : Idx) :
    Magnetofluid.euler (chart f) comoving (lift f energy) (lift f (pressure γ)) z j = 0 := by
  have dp : HasDerivAt (fun s => pressure γ (f s)) ((γ-1)*v 5) (z T₀) :=
    (hasDerivAt_pi.mp dv 5).const_mul (γ-1)
  rw [Magnetofluid.euler, geodesic hr hk, along dp]
  have de : ∂_ j (lift f (pressure γ)) z = ((γ-1)*v 5) * (if j = T₀ then 1 else 0) :=
    deriv_comp_coord _ _ T₀ z dp j
  rw [de]
  by_cases hj : j = T₀ <;> simp [comoving, Fluid.rest, Slice.time, hj]

/-- Covariant baryon and material energy conservation are equivalent
to the two scalar thermal evolution equations. -/
theorem balances_iff (hr : Gravity.Regular (chart f) z) (hk : Kinematic f (z T₀))
    (dv : HasDerivAt f v (z T₀)) (γ : ℝ) :
    (Magnetofluid.continuity (chart f) comoving (lift f (fun x => x 4)) z ∧
      Magnetofluid.energy (chart f) comoving (lift f energy) (lift f (pressure γ)) z = 0) ↔
      v 4 = -theta (f (z T₀))*f (z T₀) 4 ∧ v 5 = -γ*theta (f (z T₀))*f (z T₀) 5 := by
  have hn : HasDerivAt (fun s => f s 4) (v 4) (z T₀) := hasDerivAt_pi.mp dv 4
  have he : HasDerivAt (fun s => energy (f s)) (v 4 + v 5) (z T₀) :=
    hn.add (hasDerivAt_pi.mp dv 5)
  have dn : DifferentiableAt ℝ (lift f (fun x => x 4)) z :=
    by
      change DifferentiableAt ℝ (fun y : SpaceTime 3 => f (y T₀) 4) z
      simpa only [Function.comp_def] using hn.differentiableAt.comp z (differentiableAt_coord T₀ z)
  rw [Magnetofluid.continuity_iff (u := comoving) hr (fun _ => differentiableAt_const _) dn,
    Magnetofluid.energy, expansion hr hk, along he, along (q := fun x => x 4) hn]
  unfold lift pressure energy
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end PhyslibElectromagnetism.Curved.Bianchi
