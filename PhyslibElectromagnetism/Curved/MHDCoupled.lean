/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDHarmonic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Characteristics of the frozen Einstein–ideal-magnetofluid blocks

Use harmonic gauge at a comoving orthonormal frame. In the principal
system the metric derivatives have the same order as the fluid and
magnetic fields. Algebraic stress in Einstein's equations and connection
terms multiplying undifferentiated matter are lower order. Retain the
harmonic and magnetic constraints explicitly. This is a characteristic
calculation and does not solve the nonlinear gravitational Cauchy problem.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

/-- A unit-spatial-frequency covector with phase speed σ. -/
def covector (n : Vec) (σ : ℝ) : Form := Sum.elim (fun _ => -σ) n

/-- Principal equations for the nontrivial amplitudes of the two
frozen blocks, with both gauge and divergence constraints. -/
structure Coupled (U : Background) (n : Vec) (σ : ℝ) (H : Tensor) (A : Amplitude) : Prop where
  unit : n ⬝ᵥ n = 1
  symmetry : ∀ i j, H i j = H j i
  harmonic : ∀ i, gauge (covector n σ) H i = 0
  gravity : ∀ i j, einstein (covector n σ) H i j = 0
  matter : Mode U n A σ
  gauss : n ⬝ᵥ A.b = 0
  nonzero : (∃ i j, H i j ≠ 0) ∨ Active A

variable {U : Background} {n : Vec} {σ : ℝ} {H : Tensor} {A : Amplitude}

/-- Squared covector norm on an arbitrary unit direction. -/
theorem norm_covector (hn : n ⬝ᵥ n = 1) (σ : ℝ) :
    normSq (covector n σ) = 1 - σ^2 := by
  simp [normSq, covector, Fluid.eta, time, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [dotProduct, Fin.sum_univ_three] at hn
  linarith

/-- Every nonzero gravitational amplitude is lightlike. -/
theorem Coupled.light (h : Coupled U n σ H A) (hh : ∃ i j, H i j ≠ 0) :
    |σ| = 1 := by
  have hp := null h.symmetry h.harmonic h.gravity hh
  rw [norm_covector h.unit] at hp
  nlinarith [sq_abs σ, abs_nonneg σ]

/-- The harmonic metric and material characteristics separate strictly.
This also proves the universal speed bound in the degenerate field
orientations without division by the normal magnetic component. -/
theorem Coupled.separation (h : Coupled U n σ H A) :
    (|σ| = 1 ∧ ¬Active A) ∨ (|σ| < 1 ∧ ∀ i j, H i j = 0) := by
  rcases h.nonzero with hm | ha
  · have hl := h.light hm
    exact Or.inl ⟨hl, fun hh => (h.matter.subluminal h.unit hh).ne hl⟩
  · have hl := h.matter.subluminal h.unit ha
    exact Or.inr ⟨hl, fun i j => by
      by_contra hn
      exact hl.ne (h.light ⟨i,j,hn⟩)⟩

/-- The coupled system has no superluminal real characteristic. -/
theorem Coupled.causal (h : Coupled U n σ H A) : |σ| ≤ 1 :=
  h.separation.elim (fun h => h.1.le) (fun h => h.1.le)

/-- A pure entropy mode is stationary in the comoving frame. -/
theorem entropy_mode (U : Background) (hn : n ⬝ᵥ n = 1) :
    Coupled U n 0 0 ⟨0,0,0,1⟩ := by
  refine ⟨hn, fun _ _ => rfl, ?_, ?_, ?_, ?_, Or.inr (by simp [Active])⟩
  · simp [gauge]
  · simp [einstein, trace, ricci, gamma]
  · simp [Mode, inertia, force, induction]
  · simp

private theorem metric_zero (U : Background) (hn : n ⬝ᵥ n = 1) (hh : Mode U n A σ)
    (hb : n ⬝ᵥ A.b = 0) (ha : Active A) : Coupled U n σ 0 A := by
  refine ⟨hn, fun _ _ => rfl, ?_, ?_, hh, hb, Or.inr ha⟩
  · simp [gauge]
  · simp [einstein, trace, ricci, gamma]

/-- Alfvén propagation along a nonzero magnetic field. Both signs
of the speed σ satisfying the displayed dispersion law are allowed. -/
theorem alfven {B : ℝ} (hB : U.B = ![B,0,0]) (hs : σ ≠ 0)
    (hd : σ^2 * (4*π * U.w + B^2) = B^2) :
    Coupled U ![1,0,0] σ 0 ⟨0,![0,1,0],![0,-B/σ,0],0⟩ := by
  apply metric_zero U (by simp [dotProduct, Fin.sum_univ_three])
  · refine ⟨by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, by simp⟩
    · intro j
      fin_cases j <;> simp [inertia, force, hB, cross_apply, dotProduct, Fin.sum_univ_three]
      field_simp
      linarith
    · intro j
      fin_cases j <;> simp [induction, hB, dotProduct, Fin.sum_univ_three]
      field_simp
  · simp [dotProduct, Fin.sum_univ_three]
  · exact Or.inr (Or.inl (fun h => by
      have hh := congrFun h 1
      norm_num at hh))

/-- Concrete magnetised gas with positive density and pressure, carrying
a transverse Alfvén wave at half light speed. -/
theorem alfven_example :
    ∃ U : Background, ∃ A, Coupled U ![1,0,0] (1/2) 0 A ∧ A.b ≠ 0 := by
  let B := Real.sqrt (4*π)
  let U := gas (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) ![B,0,0]
  have hb : 0 < B := by unfold B; positivity
  refine ⟨U, _, alfven rfl (by norm_num) ?_, ?_⟩
  · change (1/2:ℝ)^2 * (4*π * (1+2*1) + B^2) = B^2
    unfold B
    rw [Real.sq_sqrt (by positivity)]
    ring
  · intro h
    have hh := congrFun h 1
    norm_num at hh
    linarith



/-- Transverse traceless plus polarisation along the first spatial axis. -/
def plus (i j : Idx) : ℝ :=
  if i = space 1 ∧ j = space 1 then 1 else if i = space 2 ∧ j = space 2 then -1 else 0

/-- Both signs of light speed are attained by nonzero harmonic metric
amplitudes, on arbitrary magnetised backgrounds. -/
theorem gravitational_wave (U : Background) (hs : σ^2 = 1) :
    Coupled U ![1,0,0] σ plus ⟨0,0,0,0⟩ := by
  have hn : (![1,0,0] : Vec) ⬝ᵥ ![1,0,0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hp (i j : Idx) : plus i j = plus j i := by
    simp [plus, and_comm]
  have hg (i : Idx) : gauge (covector ![1,0,0] σ) plus i = 0 := by
    fin_cases i <;> simp [gauge, covector, plus, Fluid.eta, time, space, Fintype.sum_sum_type,
      Fin.sum_univ_three] <;> ring
  have hr (i j : Idx) : ricci (covector ![1,0,0] σ) plus i j = 0 := by
    rw [reduced hp hg, norm_covector hn, hs]
    ring
  refine ⟨hn, hp, hg, ?_, ?_, ?_, Or.inl ⟨space 1, space 1, by simp [plus]⟩⟩
  · simp [einstein, trace, hr]
  · simp [Mode, inertia, force, induction]
  · simp

end PhyslibElectromagnetism.Curved.MHD
