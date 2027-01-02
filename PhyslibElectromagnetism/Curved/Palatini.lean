/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MetricDensity
import Mathlib.Tactic.Ring

/-!
# Ricci variation at the Levi-Civita connection

Physlib's Riemann convention is Rᵏᵢₖⱼ = ∂ₖΓᵏⱼᵢ − ∂ⱼΓᵏₖᵢ + ΓΓ − ΓΓ.
We vary the affine connection as an independent field, as in the first-order
Palatini action. The background is the Levi-Civita connection of the
metric. Even a variation with torsion gives a pure divergence after
contraction with the metric density. No curvature equation is used.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity

open GeneralRelativity Finset
open scoped SpaceTime

/-- A connection or connection perturbation in this chart, with the
upper index first. -/
abbrev Connection := SpaceTime 3 → Idx → Idx → Idx → ℝ

/-- Ricci tensor of an arbitrary connection, traced from Physlib's
Riemann tensor with exactly the same index order as CoordinateMetric. -/
def ricci (Γ : Connection) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  ∑ k, riemannOfConnectionComp (Γ x) (fun a b c d => ∂_ a (fun y => Γ y b c d) x) k i k j

/-- With the Levi-Civita connection, the connection trace agrees with Physlib’s Ricci tensor. -/
theorem ricci_christoffel (C : CoordinateMetric 3) :
    ricci C.christoffel = C.ricciComp := rfl

/-- Linearised Ricci tensor. The two quadratic terms in curvature
give four terms in its derivative. -/
def deltaRicci (Γ L : Connection) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  ∑ k, (∂_ k (fun y => L y k j i) x - ∂_ j (fun y => L y k k i) x +
    ∑ a, (L x k k a * Γ x a j i + Γ x k k a * L x a j i -
      (L x k j a * Γ x a k i + Γ x k j a * L x a k i)))

/-- The connection path is differentiated before contracting the
Ricci tensor. The last hypothesis expresses commuting the parameter
derivative with spatial and temporal derivatives in the chart. -/
theorem ricci_derivative {Γ : ℝ → Connection} {L : Connection} {x : SpaceTime 3}
    (hc : ∀ i j k, HasDerivAt (fun s => Γ s x i j k) (L x i j k) 0)
    (hd : ∀ a i j k, HasDerivAt (fun s => ∂_ a (fun y => Γ s y i j k) x)
      (∂_ a (fun y => L y i j k) x) 0) (i j : Idx) :
    HasDerivAt (fun s => ricci (Γ s) x i j) (deltaRicci (Γ 0) L x i j) 0 := by
  unfold ricci deltaRicci riemannOfConnectionComp
  refine HasDerivAt.fun_sum fun k _ =>
    ((hd k k j i).fun_sub (hd j k k i)).fun_add (HasDerivAt.fun_sum fun a _ => ?_)
  exact ((hc k k a).fun_mul (hc a j i)).fun_sub ((hc k j a).fun_mul (hc a k i))

/-- For a linear perturbation the mixed derivative hypothesis follows
from the chart product and sum rules. -/
theorem ricci_linear {C : CoordinateMetric 3} {x : SpaceTime 3} (h : Regular C x)
    (L : Connection) (hl : ∀ a i j, DifferentiableAt ℝ (fun y => L y a i j) x) (i j : Idx) :
    HasDerivAt (fun s : ℝ => ricci (C.christoffel + s • L) x i j)
      (deltaRicci C.christoffel L x i j) 0 := by
  have hc (a i j : Idx) :
      HasDerivAt (fun s : ℝ => (C.christoffel + s • L) x a i j) (L x a i j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (L x a i j)).const_add
      (C.christoffel x a i j)
  have hd (b a i j : Idx) : HasDerivAt
      (fun s : ℝ => ∂_ b (fun y => (C.christoffel + s • L) y a i j) x)
      (∂_ b (fun y => L y a i j) x) 0 := by
    have dc := C.christoffel_differentiableAt h.interior h.smooth a i j
    have e (s : ℝ) :
        ∂_ b (fun y => (C.christoffel + s • L) y a i j) x =
        ∂_ b (fun y => C.christoffel y a i j) x + s * ∂_ b (fun y => L y a i j) x := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [SpaceTime.deriv_add_at b dc ((hl a i j).const_mul s),
        SpaceTime.deriv_const_mul_at b s (hl a i j)]
    simp_rw [e]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (∂_ b (fun y => L y a i j) x)).const_add (∂_ b (fun y => C.christoffel y a i j) x)
  simpa only [zero_smul, add_zero] using
    ricci_derivative (Γ := fun s => C.christoffel + s • L) (L := L) hc hd i j

/-- The standard Einstein-Hilbert boundary vector density
w(gⁱʲ δΓᵏⱼᵢ − gⁱᵏ δΓʲⱼᵢ). -/
def boundary (C : CoordinateMetric 3) (L : Connection) (k : Idx) (x : SpaceTime 3) : ℝ :=
  ∑ i, ∑ j, (weighted C x i j * L x k j i - weighted C x i k * L x j j i)

private theorem swap₁₄ (f : Idx → Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, f i j k a) = ∑ i, ∑ j, ∑ k, ∑ a, f a j k i := by
  rw [sum_comm, sum_comm (f := fun i j => ∑ k, ∑ a, f a j k i)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_comm (f := fun i k => ∑ a, f a j k i)]
  exact sum_congr rfl fun k _ => sum_comm

private theorem cycle (f : Idx → Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, f i j k a) = ∑ i, ∑ j, ∑ k, ∑ a, f i a j k := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

private theorem contract {H : Tensor} {G L : Idx → Tensor}
    (symm : ∀ k i j, G k i j = G k j i) :
    (∑ i, ∑ j, ∑ k, ∑ a, H i j * (L k k a * G a j i + G k k a * L a j i -
      (L k j a * G a k i + G k j a * L a k i))) =
    ∑ i, ∑ j, ∑ k, ∑ a, ((H i j * G a k a - H i a * G j k a - H a j * G i k a) * L k j i -
      (H i j * G a j a - H i a * G j j a - H a j * G i j a) * L k k i) := by
  have e₁ : (∑ i, ∑ j, ∑ k, ∑ a, H i j * (G k k a * L a j i)) =
      ∑ i, ∑ j, ∑ k, ∑ a, H i j * G a k a * L k j i := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by rw [symm a a k]; ring
  have e₂ : (∑ i, ∑ j, ∑ k, ∑ a, H i j * (G k j a * L a k i)) =
      ∑ i, ∑ j, ∑ k, ∑ a, H i a * G j k a * L k j i := by
    rw [cycle (fun i j k a => H i j * (G k j a * L a k i))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
    rw [symm j a k]
    ring
  have e₃ : (∑ i, ∑ j, ∑ k, ∑ a, H i j * G a j a * L k k i) =
      ∑ i, ∑ j, ∑ k, ∑ a, H i a * G j j a * L k k i := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_comm (f := fun j k => ∑ a, H i a * G j j a * L k k i)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by rw [symm j a j]
  have e₄ : (∑ i, ∑ j, ∑ k, ∑ a, H i j * (L k k a * G a j i)) =
      ∑ i, ∑ j, ∑ k, ∑ a, H a j * G i j a * L k k i := by
    rw [swap₁₄ (fun i j k a => H i j * (L k k a * G a j i))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e₅ : (∑ i, ∑ j, ∑ k, ∑ a, H i j * (L k j a * G a k i)) =
      ∑ i, ∑ j, ∑ k, ∑ a, H a j * G i k a * L k j i := by
    rw [swap₁₄ (fun i j k a => H i j * (L k j a * G a k i))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [mul_sub, sub_mul, mul_add, sum_sub_distrib, sum_add_distrib, e₁, e₂, e₃, e₄, e₅]
  ring

variable {C : CoordinateMetric 3} {L : Connection} {x : SpaceTime 3}

private theorem boundary_deriv (h : Regular C x)
    (hl : ∀ a i j, DifferentiableAt ℝ (fun y => L y a i j) x) (k : Idx) :
    ∂_ k (boundary C L k) x =
      ∑ i, ∑ j, (∂_ k (fun y => weighted C y i j * L y k j i) x -
        ∂_ k (fun y => weighted C y i k * L y j j i) x) := by
  have h₁ (i j : Idx) : DifferentiableAt ℝ (fun y => weighted C y i j * L y k j i) x :=
    (h.diff_weighted i j).mul (hl k j i)
  have h₂ (i j : Idx) : DifferentiableAt ℝ (fun y => weighted C y i k * L y j j i) x :=
    (h.diff_weighted i k).mul (hl j j i)
  let f (i j : Idx) (y : SpaceTime 3) :=
    weighted C y i j * L y k j i - weighted C y i k * L y j j i
  have df (i j : Idx) : DifferentiableAt ℝ (f i j) x := (h₁ i j).sub (h₂ i j)
  rw [show boundary C L k = fun y => ∑ i, ∑ j, f i j y from rfl,
    SpaceTime.deriv_sum_at k (fun i y => ∑ j, f i j y)
      (fun i => DifferentiableAt.fun_sum (fun j _ => df i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [SpaceTime.deriv_sum_at k (f i) (df i)]
  exact sum_congr rfl fun j _ => SpaceTime.deriv_sub_at k (h₁ i j) (h₂ i j)

/-- Palatini's identity in divergence form. The terms quadratic in
connection and perturbation cancel the differentiated metric density.
This holds for every differentiable connection perturbation L. -/
theorem palatini (h : Regular C x)
    (hl : ∀ a i j, DifferentiableAt ℝ (fun y => L y a i j) x) :
    (∑ i, ∑ j, weighted C x i j * deltaRicci C.christoffel L x i j) =
      ∑ k, ∂_ k (boundary C L k) x := by
  have e : (∑ k, ∂_ k (boundary C L k) x) =
      ∑ i, ∑ j, ∑ k, (∂_ k (fun y => weighted C y i j * L y k j i) x -
        ∂_ j (fun y => weighted C y i j * L y k k i) x) := by
    simp only [boundary_deriv h hl]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_sub_distrib]
    rw [sum_comm]
  rw [e]
  have hp (k i j a b c : Idx) : ∂_ k (fun y => weighted C y i j * L y a b c) x =
      ∂_ k (fun y => weighted C y i j) x * L x a b c +
        weighted C x i j * ∂_ k (fun y => L y a b c) x :=
    SpaceTime.deriv_mul_at _ (h.diff_weighted i j) (hl a b c)
  simp only [deltaRicci, hp, h.weighted_deriv, mul_sum, sum_mul, sub_mul, mul_add, mul_sub,
    sum_add_distrib, sum_sub_distrib]
  have he := contract (H := weighted C x) (L := L x) (C.christoffel_symm x)
  simp only [sub_mul, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib] at he
  linear_combination he

end PhyslibElectromagnetism.Curved.Gravity
