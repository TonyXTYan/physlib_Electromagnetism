/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDCausal
public import PhyslibElectromagnetism.Curved.Palatini
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The gravitational principal block in harmonic gauge

At an event in an orthonormal frame take metric amplitude h and wave
covector ξ. The second-order part of the Einstein equations is obtained
from the Palatini variation by an affine connection increment vanishing
at the event. Its gradient is the principal Christoffel variation times
ξ. Algebraic stress terms have lower differential order.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

open SpaceTime hiding space time
open scoped SpaceTime

/-- Lorentzian trace in the local orthonormal frame. -/
def trace (H : Tensor) := ∑ k, Fluid.eta k k * H k k

/-- Squared Lorentz norm of a covector. -/
def normSq (ξ : Form) := ∑ k, Fluid.eta k k * (ξ k)^2

/-- Harmonic gauge contraction of the trace-reversed metric amplitude. -/
def gauge (ξ : Form) (H : Tensor) (i : Idx) :=
  ∑ k, Fluid.eta k k * (ξ k * H k i - ξ i * H k k / 2)

/-- Principal part of the Christoffel variation. -/
def gamma (ξ : Form) (H : Tensor) (l i j : Idx) :=
  Fluid.eta l l * (ξ i * H j l + ξ j * H i l - ξ l * H i j) / 2

/-- Ricci principal symbol in Physlib's curvature convention. -/
def ricci (ξ : Form) (H : Tensor) (i j : Idx) :=
  ∑ k, (ξ k * gamma ξ H k j i - ξ j * gamma ξ H k k i)

/-- Einstein principal symbol after trace reversal. -/
def einstein (ξ : Form) (H : Tensor) (i j : Idx) :=
  ricci ξ H i j - Fluid.eta i j * trace (ricci ξ H) / 2

/-- Affine connection perturbation realising the prescribed principal
derivatives at x. -/
def increment (x : SpaceTime 3) (ξ : Form) (H : Tensor) : Gravity.Connection :=
  fun y l i j => ∑ k, (y k - x k) * (ξ k * gamma ξ H l i j)

/-- The principal Ricci symbol arises from the library's full Palatini
variation for every background connection. -/
theorem palatini (Γ : Gravity.Connection) (x : SpaceTime 3) (ξ : Form) (H : Tensor) :
    Gravity.deltaRicci Γ (increment x ξ H) x = ricci ξ H := by
  have hz (l i j) : increment x ξ H x l i j = 0 := by simp [increment]
  have hd (r l i j : Idx) :
      ∂_ r (fun y => increment x ξ H y l i j) x = ξ r * gamma ξ H l i j := by
    unfold increment
    rw [deriv_sum_at r (fun k y => (y k - x k) * (ξ k * gamma ξ H l i j))
      (fun k => ((differentiableAt_coord k x).sub_const _).mul_const _)]
    have hc (k : Idx) :
        ∂_ r (fun y : SpaceTime 3 => (y k - x k) * (ξ k * gamma ξ H l i j)) x =
          1 * (ξ k * gamma ξ H l i j) * (if r = k then 1 else 0) :=
      deriv_comp_coord _ _ k x
        (((hasDerivAt_id' (x k)).sub_const (x k)).mul_const (ξ k * gamma ξ H l i j)) r
    simp only [hc, one_mul, mul_ite, mul_one, mul_zero]
    simp
  funext i j
  simp only [Gravity.deltaRicci, hz, hd, zero_mul, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero, ricci]

/-- In harmonic gauge the Ricci symbol is a scalar wave operator
on each symmetric metric component. -/
theorem reduced {ξ : Form} {H : Tensor} (hs : ∀ i j, H i j = H j i)
    (hg : ∀ i, gauge ξ H i = 0) (i j : Idx) :
    ricci ξ H i j = -(normSq ξ * H i j) / 2 := by
  have hh : 2 * ricci ξ H i j =
      ξ j * gauge ξ H i + ξ i * gauge ξ H j - normSq ξ * H i j := by
    unfold ricci normSq gauge
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold gamma
    rw [hs i k, hs j k, hs j i]
    ring
  rw [hg, hg] at hh
  linarith

private theorem reverse {A : Tensor}
    (h : ∀ i j, A i j - Fluid.eta i j * trace A / 2 = 0) : ∀ i j, A i j = 0 := by
  have hh : trace A = 0 := by
    have ht := h time time
    have hx := h (space 0) (space 0)
    have hy := h (space 1) (space 1)
    have hz := h (space 2) (space 2)
    simp [trace, Fintype.sum_sum_type, Fin.sum_univ_three, Fluid.eta, space, time] at *
    linarith
  intro i j
  simpa [hh] using h i j

/-- A nonzero symmetric metric mode satisfying the harmonic gauge and
Einstein principal equation has null wave covector. -/
theorem null {ξ : Form} {H : Tensor} (hs : ∀ i j, H i j = H j i)
    (hg : ∀ i, gauge ξ H i = 0) (he : ∀ i j, einstein ξ H i j = 0)
    (hn : ∃ i j, H i j ≠ 0) : normSq ξ = 0 := by
  obtain ⟨i,j,hij⟩ := hn
  have hh := reverse (A := ricci ξ H) he i j
  rw [reduced hs hg] at hh
  exact (mul_eq_zero.mp (show normSq ξ * H i j = 0 by linarith)).resolve_right hij


end PhyslibElectromagnetism.Curved.MHD
