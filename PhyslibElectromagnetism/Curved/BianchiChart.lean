/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Adiabatic
public import PhyslibElectromagnetism.Curved.BianchiFlow
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bianchi I metric and its Levi-Civita connection

The spacetime coordinates are (t,x,y,z) in proper-time gauge. The first
two state variables are scale factors, and the next two are prescribed
to be their logarithmic derivatives. No Einstein equation or material
evolution is used to evaluate the connection.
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

/-- Expand a spacetime contraction in the coordinate basis. -/
theorem four (q : Idx → ℝ) : ∑ i, q i = q T₀ + (q X₁ + q Y₂ + q Z₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

/-- Diagonal tensor with common x and y components. -/
def diagonal (u v w : ℝ) (i j : Idx) :=
  if i = j then if i = T₀ then u else if i = Z₃ then w else v else 0

/-- Metric components with transverse scale A and axial scale D. -/
def metric (x : State) := diagonal (-1) (x 0 ^ 2) (x 1 ^ 2)

/-- Inverse metric in the same coordinate order. -/
def inverse (x : State) := diagonal (-1) (x 0 ^ 2)⁻¹ (x 1 ^ 2)⁻¹

/-- Invertibility follows from positive initial scale factors propagated
by the flow. -/
theorem inverse_identity (hp : Physical x) (i j : Idx) :
    (∑ k, metric x i k * inverse x k j) = if i = j then 1 else 0 := by
  have ha := hp.1.ne'
  have hd := hp.2.1.ne'
  rw [four]
  fin_cases i <;> fin_cases j <;> simp [metric, inverse, diagonal, ha, hd]

/-- Axisymmetric Bianchi I in Physlib's chart interface. -/
def chart (f : ℝ → State) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun y => metric (f (y T₀))) (fun y => inverse (f (y T₀)))
    {y | Physical (f (y T₀))}
    (fun _ i j => by
      by_cases h : i = j
      · rw [h]
      · simp [metric, diagonal, h, Ne.symm h])
    (fun _ hx => inverse_identity hx)

/-- Components of the covariant metric. -/
@[simp] theorem chart_g (f : ℝ → State) (z : SpaceTime 3) (i j : Idx) :
    (chart f).gComp z i j = metric (f (z T₀)) i j := by simp [chart]

/-- Components of the contravariant inverse. -/
@[simp] theorem chart_gi (f : ℝ → State) (z : SpaceTime 3) (i j : Idx) :
    (chart f).ginvComp z i j = inverse (f (z T₀)) i j := by simp [chart]

/-- The kinematic equations for the transverse and longitudinal
expansion rates. They fix the meaning of the two velocity variables. -/
def Kinematic (f : ℝ → State) (t : ℝ) :=
  HasDerivAt (fun s => f s 0) (f t 2 * f t 0) t ∧
  HasDerivAt (fun s => f s 1) (f t 3 * f t 1) t

/-- Evolution includes the kinematic equations. -/
theorem Evolves.kinematic (h : Evolves γ f t) : Kinematic f t :=
  ⟨(evolves_iff.mp h).1, (evolves_iff.mp h).2.1⟩

/-- Angularly symmetric array for the only possibly nonzero connection
coefficients, with t the time index and i spatial. -/
def table (u v h k : ℝ) (l i j : Idx) : ℝ :=
  if l = T₀ then diagonal 0 u v i j
  else if (i = T₀ ∧ j = l) ∨ (j = T₀ ∧ i = l) then if l = Z₃ then k else h
  else 0

/-- Sparse coefficients Γᵗᵢᵢ and Γⁱₜᵢ. -/
def gamma (x : State) := table (x 2 * x 0^2) (x 3 * x 1^2) (x 2) (x 3)

/-- Directional derivative of the chart metric along proper time. -/
def metricRate (x : State) := diagonal 0 (2 * x 2 * x 0^2) (2 * x 3 * x 1^2)

private theorem metric_rate (h : Kinematic f t) (i j : Idx) :
    HasDerivAt (fun s => metric (f s) i j) (metricRate (f t) i j) t := by
  have d (i j : Fin 7) (hv : HasDerivAt (fun s => f s i) (f t j * f t i) t) :
      HasDerivAt (fun s => f s i ^ 2) (2 * f t j * f t i^2) t := by
    convert hv.pow 2 using 1
    norm_num
    ring
  unfold metric metricRate diagonal
  split_ifs
  all_goals first
    | exact hasDerivAt_const _ _
    | exact d 1 3 h.2
    | exact d 0 2 h.1

set_option maxHeartbeats 2000000 in
private theorem values (hp : Physical x) (k i j : Idx) :
    (1/2 : ℝ) * (∑ l, inverse x k l *
      (metricRate x j l * (if i = T₀ then 1 else 0) +
      metricRate x i l * (if j = T₀ then 1 else 0) -
      metricRate x i j * (if l = T₀ then 1 else 0))) = gamma x k i j := by
  have ha := hp.1.ne'
  have hd := hp.2.1.ne'
  rw [four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [metricRate, inverse, gamma, table, diagonal] <;> field_simp

/-- The 64 Christoffel symbols of the metric follow from the two
kinematic equations at the time of the event. -/
theorem christoffel (hp : Physical (f (z T₀))) (h : Kinematic f (z T₀)) (k i j : Idx) :
    (chart f).christoffel z k i j = gamma (f (z T₀)) k i j := by
  have d (i j l : Idx) :
      ∂_ l (fun y : SpaceTime 3 => metric (f (y T₀)) i j) z =
      metricRate (f (z T₀)) i j * (if l = T₀ then 1 else 0) :=
    deriv_comp_coord _ _ T₀ z (metric_rate h i j) l
  simp only [CoordinateMetric.christoffel, chart_g, chart_gi, d]
  exact values hp k i j

/-- Proper-time derivative of the connection for an arbitrary state
derivative v. Only its expansion-rate components enter this formula. -/
def gammaRate (x v : State) :=
  table ((v 2 + 2*x 2^2) * x 0^2) ((v 3 + 2*x 3^2) * x 1^2) (v 2) (v 3)

private theorem gamma_rate (h : Kinematic f t) (dv : HasDerivAt f v t) (l i j : Idx) :
    HasDerivAt (fun s => gamma (f s) l i j) (gammaRate (f t) v l i j) t := by
  have dH := hasDerivAt_pi.mp dv 2
  have dK := hasDerivAt_pi.mp dv 3
  have d (i j : Fin 7) (hd : HasDerivAt (fun s => f s i) (v i) t)
      (ha : HasDerivAt (fun s => f s j) (f t i * f t j) t) :
      HasDerivAt (fun s => f s i * f s j ^ 2) ((v i + 2*f t i^2) * f t j^2) t := by
    convert hd.fun_mul (ha.pow 2) using 1
    norm_num
    ring
  unfold gamma gammaRate table diagonal
  split_ifs
  all_goals first
    | exact hasDerivAt_const _ _
    | exact dH
    | exact dK
    | exact d 2 0 dH h.1
    | exact d 3 1 dK h.2

/-- Derivative of a Christoffel symbol when kinematics holds on a
neighbourhood, without any assumption on the dynamical field equations. -/
theorem christoffel_rate (hp : Physical (f (z T₀)))
    (h : ∀ᶠ s in 𝓝 (z T₀), Kinematic f s) (dv : HasDerivAt f v (z T₀)) (p l i j : Idx) :
    ∂_ p (fun y => (chart f).christoffel y l i j) z =
      gammaRate (f (z T₀)) v l i j * (if p = T₀ then 1 else 0) := by
  have he : (fun y => (chart f).christoffel y l i j) =ᶠ[𝓝 z]
      fun y : SpaceTime 3 => gamma (f (y T₀)) l i j := by
    have ht := (differentiableAt_coord T₀ z).continuousAt
    have hs := dv.continuousAt.preimage_mem_nhds (physical_open.mem_nhds hp)
    filter_upwards [ht.preimage_mem_nhds hs, ht.preimage_mem_nhds h] with y hy hk
    exact christoffel hy hk l i j
  exact (deriv_congr_nhds p he).trans
    (deriv_comp_coord _ _ T₀ z (gamma_rate h.self_of_nhds dv l i j) p)

end PhyslibElectromagnetism.Curved.Bianchi
