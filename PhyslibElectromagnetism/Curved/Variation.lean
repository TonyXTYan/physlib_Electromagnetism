/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Basic
import Mathlib.Tactic.Ring

/-!
# Exterior calculus and the first variation of Maxwell's Lagrangian

The quadratic contraction includes both orders of each antisymmetric pair.
The test covector is varied in one component at a time. At fixed geometry
we keep the term of order two exactly, so differentiating the integrated
action will require no uniform remainder assumption.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Curved
open scoped SpaceTime
open SpaceTime

variable {A : SpaceTime 3 → Form} {x : SpaceTime 3}

/-- Adding the gradient of a locally C² scalar leaves dA unchanged wherever
the components of A are differentiable. -/
theorem gauge {χ : SpaceTime 3 → ℝ} (hχ : ContDiffAt ℝ 2 χ x)
    (hA : ∀ i, DifferentiableAt ℝ (fun y => A y i) x) :
    field (fun y i => A y i + ∂_ i χ y) x = field A x := by
  funext i j
  simp only [field, curl, deriv_add_at i (hA j) (deriv_differentiableAt j hχ),
    deriv_add_at j (hA i) (deriv_differentiableAt i hχ), deriv_comm_at i j hχ]
  ring

/-- The homogeneous Maxwell equation follows from a locally C² potential
without a hypothesis on the metric. -/
theorem bianchi (hA : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x) : closed (field A) x := by
  intro i j k
  simp only [field, curl, deriv_sub_at _ (deriv_differentiableAt _ (hA _))
    (deriv_differentiableAt _ (hA _)), deriv_comm_at i j (hA k), deriv_comm_at j k (hA i),
    deriv_comm_at k i (hA j)]
  ring

private def pairing (gi F G : Tensor) : ℝ := ∑ i, ∑ j, F i j * raise gi G i j

private theorem pairing_symm {gi : Tensor} (hg : ∀ i j, gi i j = gi j i) (F G : Tensor) :
    pairing gi F G = pairing gi G F := by
  let L (F G : Tensor) (u v : Idx × Idx) :=
    F u.1 u.2 * (gi u.1 v.1 * gi u.2 v.2 * G v.1 v.2)
  have expand (F G : Tensor) : pairing gi F G = ∑ u, ∑ v, L F G u v := by
    simp only [pairing, raise, Fintype.sum_prod_type, L, Finset.mul_sum]
  rw [expand, expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  dsimp [L]
  rw [hg u.1 v.1, hg u.2 v.2]
  ring

private theorem expand_invariant {gi : Tensor} (hg : ∀ i j, gi i j = gi j i)
    (F G : Tensor) (s : ℝ) :
    invariant gi (fun i j => F i j + s * G i j) =
    invariant gi F + 2 * s * pairing gi G F + s ^ 2 * invariant gi G := by
  have h (i j : Idx) : raise gi (fun a b => F a b + s * G a b) i j =
      raise gi F i j + s * raise gi G i j := by
    simp only [raise, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [show 2 * s * pairing gi G F = s * (pairing gi G F + pairing gi F G) by
    rw [pairing_symm hg F G]; ring]
  simp only [invariant, pairing, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Field change from varying only component j of the potential, with
p the coordinate gradient of the test scalar. -/
def wedge (j : Idx) (p : Form) : Tensor :=
  curl (fun a b => if b = j then p a else 0)

private theorem wedge_pairing (gi F : Tensor) (h : ∀ i j, F i j = -F j i)
    (j : Idx) (p : Form) :
    pairing gi (wedge j p) F = 2 * ∑ i, raise gi F i j * p i := by
  simp only [pairing, wedge, curl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i k => if i = j then p k * raise gi F i k else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_skew gi F h j i]
  ring

/-- Gaussian Maxwell action density including +JⁱAᵢ. The supplied J·A is
a scalar and w is the metric volume factor in the chosen chart. -/
def lagrangian (w : ℝ) (gi F : Tensor) (JA : ℝ) : ℝ :=
  w * (JA - invariant gi F / (16 * Real.pi))

/-- Exact finite perturbation of the action density. F is antisymmetric,
the inverse metric symmetric and J fixed. The test scalar has value u and
gradient p at the event. -/
theorem lagrangian_change (w : ℝ) (gi F : Tensor) (hg : ∀ i j, gi i j = gi j i)
    (hf : ∀ i j, F i j = -F j i) (j : Idx) (p : Form) (u JA J s : ℝ) :
    lagrangian w gi (fun a b => F a b + s * wedge j p a b) (JA + s * J * u) -
      lagrangian w gi F JA =
      s * (w * J * u - (∑ i, w * raise gi F i j * p i) / (4 * Real.pi)) +
      s ^ 2 * lagrangian w gi (wedge j p) 0 := by
  unfold lagrangian
  rw [expand_invariant hg, wedge_pairing gi F hf]
  simp only [mul_assoc w, ← Finset.mul_sum]
  ring

end PhyslibElectromagnetism.Curved
