/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDFrame
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# First variations of the physical ideal magnetofluid currents

Differentiate along arbitrary smooth paths through a comoving state.
The Lorentz-factor and enthalpy derivatives drop out of the momentum
variation there. In the momentum flux the divergence of the perturbed
magnetic field appears explicitly. The magnetic Gauss constraint
eliminates just this term.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

variable {s a c : ℝ} {u v : ℝ → Vec} {U V : Vec}

private theorem cross_rate (hu : HasDerivAt u U s) (hv : HasDerivAt v V s) :
    HasDerivAt (fun r => u r ⨯₃ v r) (U ⨯₃ v s + u s ⨯₃ V) s := by
  apply hasDerivAt_pi.mpr
  intro i
  have h (j k : Fin 3) := (hasDerivAt_pi.mp hu j).fun_mul (hasDerivAt_pi.mp hv k)
  fin_cases i
  · convert (h 1 2).fun_sub (h 2 1) using 1
    · simp [cross_apply]
    change (U ⨯₃ v s) 0 + (u s ⨯₃ V) 0 = _
    simp [cross_apply]
    ring
  · convert (h 2 0).fun_sub (h 0 2) using 1
    · simp [cross_apply]
    change (U ⨯₃ v s) 1 + (u s ⨯₃ V) 1 = _
    simp [cross_apply]
    ring
  · convert (h 0 1).fun_sub (h 1 0) using 1
    · simp [cross_apply]
    change (U ⨯₃ v s) 2 + (u s ⨯₃ V) 2 = _
    simp [cross_apply]
    ring

private theorem dot_rate (hu : HasDerivAt u U s) (hv : HasDerivAt v V s) :
    HasDerivAt (fun r => u r ⬝ᵥ v r) (U ⬝ᵥ v s + u s ⬝ᵥ V) s := by
  have h (j : Fin 3) := (hasDerivAt_pi.mp hu j).fun_mul (hasDerivAt_pi.mp hv j)
  convert ((h 0).fun_add (h 1)).fun_add (h 2) using 1
  · simp [dotProduct, Fin.sum_univ_three]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Inertia tensor acting on a velocity increment at rest. -/
def inertia (w : ℝ) (B v : Vec) (j : Fin 3) :=
  w * v j + ((B ⨯₃ v) ⨯₃ B) j / (4*π)

/-- Pressure and magnetic force symbol on the Gauss constraint. -/
def force (B n : Vec) (p : ℝ) (b : Vec) (j : Fin 3) :=
  p * n j + ((B ⬝ᵥ b) * n j - (B ⬝ᵥ n) * b j) / (4*π)

/-- Component derivative of the spatial stress. -/
def tension (B : Vec) (p : ℝ) (b : Vec) (i j : Fin 3) :=
  (if i = j then p + (B ⬝ᵥ b) / (4*π) else 0) -
    (b i * B j + B i * b j) / (4*π)

/-- The longitudinal piece discarded in the constrained force symbol
is exactly proportional to magnetic divergence. -/
theorem force_eq (B n : Vec) (p : ℝ) (b : Vec) (j : Fin 3) :
    (∑ i, n i * tension B p b i j) =
      force B n p b j - (n ⬝ᵥ b) * B j / (4*π) := by
  fin_cases j <;> simp [force, tension, dotProduct, Fin.sum_univ_three] <;> ring

variable {e p W : ℝ → ℝ} {B : ℝ → Vec} {b : Vec} {d : ℝ}

/-- Differentiating the exact ideal momentum density yields magnetic
inertia. No assumption on the path derivatives of e, p or W is needed
beyond their existence. -/
theorem momentum_rate (he : HasDerivAt e a s) (hp : HasDerivAt p c s)
    (hw : HasDerivAt W d s) (hv : HasDerivAt v V s) (hb : HasDerivAt B b s)
    (hW : W s = 1) (hV : v s = 0) (j : Fin 3) :
    HasDerivAt (fun r => -total (e r) (p r) (W r) (v r) (B r ⨯₃ v r) (B r) time (space j))
      (inertia (e s + p s) (B s) V j) s := by
  simp only [momentum_eq, momentum]
  have hx := cross_rate (cross_rate hb hv) hb
  convert (((he.fun_add hp).fun_mul (hw.fun_pow 2)).fun_mul
    (hasDerivAt_pi.mp hv j)).fun_add ((hasDerivAt_pi.mp hx j).div_const (4*π)) using 1
  simp [hW, hV, inertia]

/-- Differentiating the full spatial stress at rest preserves magnetic
pressure and both variations of the tension term. -/
theorem flux_rate (he : HasDerivAt e a s) (hp : HasDerivAt p c s)
    (hw : HasDerivAt W d s) (hv : HasDerivAt v V s) (hb : HasDerivAt B b s)
    (hV : v s = 0) (i j : Fin 3) :
    HasDerivAt (fun r => total (e r) (p r) (W r) (v r) (B r ⨯₃ v r) (B r)
      (space i) (space j)) (tension (B s) c b i j) s := by
  have hx := cross_rate hb hv
  have A := (((he.fun_add hp).fun_mul (hw.fun_pow 2)).fun_mul
    (hasDerivAt_pi.mp hv i)).fun_mul (hasDerivAt_pi.mp hv j)
  have P := hp.fun_add (((dot_rate hx hx).fun_add (dot_rate hb hb)).div_const (8*π))
  have T := (((hasDerivAt_pi.mp hx i).fun_mul (hasDerivAt_pi.mp hx j)).fun_add
    ((hasDerivAt_pi.mp hb i).fun_mul (hasDerivAt_pi.mp hb j))).div_const (4*π)
  simp only [flux_eq, flux, tension]
  split_ifs
  · convert (A.fun_add P).fun_sub T using 1
    simp [hV, dotProduct_comm b (B s)]
    ring
  · convert (A.fun_add (hasDerivAt_const s (0:ℝ))).fun_sub T using 1
    simp [hV]

/-- First variation of the exact induction flux at rest. -/
theorem induction_rate (hv : HasDerivAt v V s) (hb : HasDerivAt B b s)
    (hV : v s = 0) (n : Vec) (j : Fin 3) :
    HasDerivAt (fun r => induction n (v r) (B r) j) (induction n V (B s) j) s := by
  have hn := hasDerivAt_const s n
  convert ((dot_rate hn hv).fun_mul (hasDerivAt_pi.mp hb j)).fun_sub
    ((dot_rate hn hb).fun_mul (hasDerivAt_pi.mp hv j)) using 1
  · rfl
  simp [induction, hV]


end PhyslibElectromagnetism.Curved.MHD
