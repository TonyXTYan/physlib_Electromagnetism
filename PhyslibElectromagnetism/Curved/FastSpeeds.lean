/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastBalance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strict hyperbolicity and causal characteristic speeds

Diagonalise the two primitive equations by R = y + 2q and S = y − 2q.
The two speeds are the relativistic compositions of the material
velocity with ±tanh q. In the nonvacuum region R > S they are distinct
and strictly between −1 and 1.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

variable {t x a b c d : ℝ} {f g : Profile} {F : Flow}

/-- Linear combinations preserve the full curve derivative rule. -/
theorem Jet.linear (hf : Jet f t x a b) (hg : Jet g t x c d) (A B : ℝ) :
    Jet (fun s z => A * f s z + B * g s z) t x (A*a+B*c) (A*b+B*d) := by
  intro u v s u' v' hu hv du dv
  convert ((hf hu hv du dv).const_mul A).fun_add ((hg hu hv du dv).const_mul B) using 1
  ring

/-- The two Riemann invariants travel with speeds speed R S and speed S R. -/
def speed (R S : ℝ) := tanh ((3 * R + S) / 4)

/-- Right-going Riemann invariant. -/
def Flow.R (F : Flow) (t x : ℝ) := F.y t x + 2 * F.q t x

/-- Left-going Riemann invariant. -/
def Flow.S (F : Flow) (t x : ℝ) := F.y t x - 2 * F.q t x

/-- Every nonvacuum event lies in the strict ordering region. -/
theorem Flow.ordered (F : Flow) (t x : ℝ) : F.S t x < F.R t x := by
  unfold Flow.R Flow.S
  linarith [F.positive t x]

/-- Derivative of the speed as a function of the combined rapidity. -/
theorem tanh_rate (z : ℝ) : HasDerivAt tanh (1 / cosh z ^ 2) z := by
  rw [show tanh = (fun r => sinh r / cosh r) by funext r; exact tanh_eq_sinh_div_cosh r]
  convert (hasDerivAt_sinh z).fun_div (hasDerivAt_cosh z) (cosh_pos z).ne' using 1
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

/-- Hyperbolic tangent is strictly increasing. -/
theorem tanh_increasing : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(tanh_rate z).deriv]
  exact one_div_pos.mpr (sq_pos_of_pos (cosh_pos z))

/-- No characteristic can reach the light cone at finite rapidity. -/
theorem subluminal (R S : ℝ) : |speed R S| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_tanh _, tanh_lt_one _⟩

/-- Strict hyperbolicity follows from positive density. -/
theorem hyperbolic {R S : ℝ} (h : S < R) : speed S R < speed R S :=
  tanh_increasing (by linarith : (3*S+R)/4 < (3*R+S)/4)

/-- Both fields are genuinely nonlinear, with strictly positive derivative
of each speed in the corresponding invariant. -/
theorem nonlinear (R S : ℝ) :
    HasDerivAt (fun z => speed z S) (3 / (4 * cosh ((3*R+S)/4)^2)) R ∧
      0 < 3 / (4 * cosh ((3*R+S)/4)^2) := by
  have hp := cosh_pos ((3*R+S)/4)
  refine ⟨?_, by positivity⟩
  have hd := (((hasDerivAt_id' R).const_mul 3).add_const S).div_const 4
  convert (tanh_rate _).comp R hd using 1
  · rfl
  ring

/-- Rest-frame squared speed as the sum of thermal and magnetic restoring
terms divided by total inertia. -/
theorem sound (L : Law) (y q : ℝ) (hq : 0 < q) :
    let U := state L y q hq
    tanh q ^ 2 = (2 * U.p + U.b ^ 2 / (4 * π)) /
      (U.e + U.p + U.b ^ 2 / (4 * π)) := by
  let U := state L y q hq
  have hn := U.density_pos
  have hc := cosh_pos q
  have hP : 2 * U.pressure = 2 * U.p + U.b ^ 2 / (4 * π) := by
    unfold State.pressure
    ring
  have he : U.e + U.p + U.b ^ 2 / (4 * π) = cosh q ^ 2 * U.n :=
    (div_eq_iff hn.ne').mp (enthalpy_eq L y q hq)
  change tanh q ^ 2 = (2 * U.p + U.b ^ 2 / (4 * π)) / _
  have hp : U.pressure = U.n * sinh q ^ 2 / 2 := pressure_eq L y q hq
  rw [← hP, hp, he, tanh_eq_sinh_div_cosh]
  field_simp

/-- The two primitive equations diagonalise with a constant change
of dependent variables and strictly positive row multipliers. -/
theorem diagonal (y q a b c d : ℝ) :
    massEq y q a b c d = 0 ∧ forceEq y q a b c d = 0 ↔
      (a+2*c) + speed (y+2*q) (y-2*q) * (b+2*d) = 0 ∧
      (a-2*c) + speed (y-2*q) (y+2*q) * (b-2*d) = 0 := by
  have aux (z A B : ℝ) :
      A + tanh z * B = 0 ↔ cosh z * A + sinh z * B = 0 := by
    rw [tanh_eq_sinh_div_cosh, ← mul_eq_zero_iff_left (cosh_pos z).ne']
    have h := (cosh_pos z).ne'
    field_simp
  unfold speed
  rw [show (3*(y+2*q) + (y-2*q))/4 = y+q by ring,
    show (3*(y-2*q) + (y+2*q))/4 = y-q by ring, aux, aux,
    cosh_add, sinh_add, cosh_sub, sinh_sub]
  unfold massEq forceEq
  constructor <;> rintro ⟨hm, hp⟩ <;> constructor <;> linarith

/-- All six physical current balances are equivalent to transport of
the two Riemann invariants along the magnetosonic characteristics. -/
theorem transport_iff (L : Law) (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    Balance L F t x ↔
      (a+2*c) + speed (F.R t x) (F.S t x) * (b+2*d) = 0 ∧
      (a-2*c) + speed (F.S t x) (F.R t x) * (b-2*d) = 0 :=
  (balance_iff L hy hq).trans (diagonal _ _ _ _ _ _)

/-- Time and space derivatives for the right invariant. -/
theorem Jet.right (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    Jet F.R t x (a+2*c) (b+2*d) := by
  intro u v s i j hu hv du dv
  simpa [Flow.R] using hy.linear hq 1 2 hu hv du dv

/-- Time and space derivatives for the left invariant. -/
theorem Jet.left (hy : Jet F.y t x a b) (hq : Jet F.q t x c d) :
    Jet F.S t x (a-2*c) (b-2*d) := by
  intro u v s i j hu hv du dv
  simpa [Flow.S, sub_eq_add_neg] using hy.linear hq 1 (-2) hu hv du dv

/-- A pointwise classical solution of the transverse system. -/
def Solves (L : Law) (F : Flow) (t x : ℝ) :=
  (∃ a b c d, Jet F.y t x a b ∧ Jet F.q t x c d) ∧ Balance L F t x


end PhyslibElectromagnetism.Curved.Fast
