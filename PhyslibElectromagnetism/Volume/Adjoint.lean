/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-!
# Sensitivity of a finite electromagnetic evolution

Use real E and impedance-scaled H in V/m on finite sets of unconstrained
degrees of freedom. At each step A maps electric variations to the
magnetic increment and B maps magnetic variations to the electric
increment, with the signs, material factors and step size included.
G is the direct change of the electric increment per dimensionless
material parameter at fixed updated magnetic field. Assume prescribed
sources independent of the parameter and fixed initial fields. All
weights, including quadrature, enter the observations. No assumption
of invertible propagation or time reversal is needed.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Adjoint
open Matrix Finset

variable {E H P : Type} [Fintype E] [Fintype H] [Fintype P]

/-- A fixed electric impulse b, divided by a differentiable relative
permittivity ε with nonzero value, has this directional derivative.
The result applies at fixed magnetic field. -/
theorem electric_increment {ε : ℝ → ℝ} {x d : ℝ} (b : ℝ)
    (h : HasDerivAt ε d x) (hne : ε x ≠ 0) :
    HasDerivAt (fun t => b / ε t) (-(b / ε x) * d / ε x) x := by
  simp only [div_eq_mul_inv]
  convert (h.inv hne).const_mul b using 1
  ring

/-- Transpose the linearised magnetic and electric kicks in reverse
order. u,v are field variations, p a material direction and l,m the
covectors on the new fields. Pairs use unweighted component sums. -/
theorem step (A : Matrix H E ℝ) (B : Matrix E H ℝ) (G : Matrix E P ℝ)
    (u l : E → ℝ) (v m : H → ℝ) (p : P → ℝ) :
    (u + B *ᵥ (v + A *ᵥ u) + G *ᵥ p) ⬝ᵥ l + (v + A *ᵥ u) ⬝ᵥ m =
    u ⬝ᵥ (l + Aᵀ *ᵥ (m + Bᵀ *ᵥ l)) + v ⬝ᵥ (m + Bᵀ *ᵥ l) + p ⬝ᵥ Gᵀ *ᵥ l := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_transpose_mulVec]
  rw [mulVec_add, add_dotProduct, dotProduct_comm (Bᵀ *ᵥ l), dotProduct_transpose_mulVec B (A *ᵥ u) l]
  simp only [dotProduct_comm l, dotProduct_comm m]
  ring

/-- Along an arbitrary finite trajectory with a zero initial variation
and zero terminal costate, the total weighted electric observation
equals the material direction paired with all accumulated sensitivities.
The forward and adjoint recurrences are required only on the horizon.
The weight r at t observes the electric field *after* step t. -/
theorem response (N : ℕ) (A : ℕ → Matrix H E ℝ) (B : ℕ → Matrix E H ℝ)
    (G : ℕ → Matrix E P ℝ) (u l r : ℕ → E → ℝ) (v m : ℕ → H → ℝ) (p : P → ℝ)
    (hu : u 0 = 0) (hv : v 0 = 0) (hl : l N = 0) (hm : m N = 0)
    (mag : ∀ t < N, v (t+1) = v t + A t *ᵥ u t)
    (elec : ∀ t < N, u (t+1) = u t + B t *ᵥ v (t+1) + G t *ᵥ p)
    (backH : ∀ t < N, m t = m (t+1) + (B t)ᵀ *ᵥ (l (t+1) + r t))
    (backE : ∀ t < N, l t = l (t+1) + r t + (A t)ᵀ *ᵥ m t) :
    ∑ t ∈ range N, u (t+1) ⬝ᵥ r t =
    ∑ t ∈ range N, p ⬝ᵥ (G t)ᵀ *ᵥ (l (t+1) + r t) := by
  let work := fun t => u t ⬝ᵥ l t + v t ⬝ᵥ m t
  have localEq (t : ℕ) (ht : t ∈ range N) :
      u (t+1) ⬝ᵥ r t = p ⬝ᵥ (G t)ᵀ *ᵥ (l (t+1) + r t) - (work (t+1) - work t) := by
    have lt := mem_range.mp ht
    have h := step (A t) (B t) (G t) (u t) (l (t+1) + r t) (v t) (m (t+1)) p
    rw [← mag t lt, ← elec t lt, ← backH t lt, ← backE t lt, dotProduct_add] at h
    unfold work
    rw [← add_sub_cancel_left (u (t+1) ⬝ᵥ l (t+1)) (u (t+1) ⬝ᵥ r t),
      ← add_sub_cancel_right (u (t+1) ⬝ᵥ l (t+1) + u (t+1) ⬝ᵥ r t) (v (t+1) ⬝ᵥ m (t+1)), h]
    ring
  rw [sum_congr rfl localEq, sum_sub_distrib, sum_range_sub]
  simp [work, hu, hv, hl, hm]

end PhyslibElectromagnetism.Adjoint
