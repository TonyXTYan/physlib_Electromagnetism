/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Laser
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# From a two-level dissipative generator to the class-B equations

Work in the real resonant sector in a rotating frame. Excited level
first, D the population difference, P twice the real off-diagonal entry.
The other quadrature is zero. Physical states have D²+P² ≤ 1. The
generator identity is algebraic on the entire real plane. Time in seconds,
real dimensionless cavity envelope E, gE the Rabi rate, k the matter to
field coupling and l the amplitude leakage rate, all rates in s⁻¹.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Laser


/-- Unit-trace two-level state on the resonant meridian. -/
def state (D P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+D)/2, P/2; P/2, (1-D)/2]

/-- Lindblad dissipator for a real jump matrix. Transpose is adjoint
on this sector. -/
def jump (J ρ : Matrix (Fin 2) (Fin 2) ℝ) :=
  J*ρ*J.transpose - (1/2 : ℝ) • (J.transpose*J*ρ + ρ*J.transpose*J)

/-- Rotating-wave generator with pump u, decay d and pure dephasing h.
Use nonnegative rates. A = −iH/ℏ is real skew-symmetric on resonance. -/
def generator (Ω u d h : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ) :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,-Ω/2; Ω/2,0]
  A*ρ - ρ*A + u • jump !![0,1;0,0] ρ + d • jump !![0,0;1,0] ρ +
    (h/2) • jump !![1,0;0,-1] ρ

/-- Population recovery, stimulated depletion and transverse damping
follow by evaluating the matrix generator. The other entries follow
at once, showing closure and zero derivative of the trace. -/
theorem bloch (Ω u d h D P : ℝ) :
    let dx := u-d-(u+d)*D-Ω*P
    let dp := Ω*D-((u+d)/2+h)*P
    generator Ω u d h (state D P) = !![dx/2,dp/2;dp/2,-dx/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [generator, state, jump, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] <;>
    norm_num <;> ring

/-- Exact correction to the two rate equations. The input is the
two-level master equation on the resonant sector and the scalar
cavity equation dE = k P − l E. Set A to the population lifetime,
B to inverse threshold inversion and J to the intensity scale. Then
x = B D, s = J E², r = A B (u−d). No polarisation derivative is dropped.
For example u = 3, d = 1, h = 0, g = k = 3, l = 1 are admissible. -/
theorem reduction (u d h g k l E D P dE dD dP : ℝ)
    (ha : 0 < u+d) (hh : 0 ≤ h) (hl : 0 < l)
    (master : (!![dD/2,dP/2;dP/2,-dD/2] : Matrix (Fin 2) (Fin 2) ℝ) = generator (g*E) u d h (state D P))
    (cavity : dE = k*P-l*E) :
    let Γ := (u+d)/2+h
    let A := 1/(u+d)
    let B := g*k/(Γ*l)
    let J := A*g^2/Γ
    let x := B*D
    let s := J*E^2
    let r := A*B*(u-d)
    A*B*dD = r-x-x*s + A*B*g*E*dP/Γ ∧
    J*E*dE/l = (x-1)*s - J*E*k*dP/(l*Γ) := by
  rw [bloch] at master
  have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) master
  have hp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) master
  simp at hd hp
  have dx : dD = u-d-(u+d)*D-g*E*P := by linarith
  have dy : dP = g*E*D-((u+d)/2+h)*P := by linarith
  have hg : 0 < (u+d)/2+h := by linarith
  dsimp only
  rw [cavity, dx, dy]
  constructor <;> field_simp <;> ring

/-- The field-to-intensity chain rule supplies the left side of the
photon equation after multiplication by the photon lifetime 1/(2l). -/
theorem intensity_derivative (E : ℝ → ℝ) (t v J : ℝ) (he : HasDerivAt E v t) :
    HasDerivAt (fun z => J*(E z)^2) (2*J*E t*v) t := by
  convert (he.pow 2).const_mul J using 1
  norm_num
  ring

/-- At a stationary point the full matrix equation selects the same
dark and bright branches as the reduced laser without assuming rapid
polarisation decay. Above threshold a dark solution still exists. -/
theorem stationary (u d h g k l E D P : ℝ)
    (ha : 0 < u+d) (hh : 0 ≤ h) (hl : 0 < l)
    (master : generator (g*E) u d h (state D P) = 0)
    (cavity : k*P-l*E = 0) :
    let Γ := (u+d)/2+h
    let B := g*k/(Γ*l)
    let x := B*D
    let s := 1/(u+d)*g^2/Γ*E^2
    let r := 1/(u+d)*B*(u-d)
    (x=r ∧ s=0) ∨ (x=1 ∧ s=r-1) := by
  have hm : (!![(0:ℝ)/2,0/2;0/2,-0/2] : Matrix (Fin 2) (Fin 2) ℝ) = generator (g*E) u d h (state D P) := by
    rw [master]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨hx,hs⟩ := reduction u d h g k l E D P 0 0 0 ha hh hl hm cavity.symm
  dsimp only
  apply (equilibria _ _ _).mp
  simp only [mul_zero, zero_div, add_zero, sub_zero] at hx hs
  exact ⟨hx.symm,hs.symm⟩


open Set

private theorem envelope (f v : ℝ → ℝ) (Γ M T : ℝ) (hg : 0 < Γ) (ht : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (v t - Γ*f t) t)
    (hv : ∀ t ∈ Icc 0 T, v t ≤ M) :
    Γ*f T ≤ M+(Γ*f 0-M)*Real.exp (-(Γ*T)) := by
  let b (t : ℝ) := Real.exp (Γ*t)*(M-Γ*f t)
  have db (t : ℝ) (h : t ∈ Icc 0 T) :
      HasDerivAt b (Real.exp (Γ*t)*Γ*(M-v t)) t := by
    have he := ((hasDerivAt_id' t).const_mul Γ).exp
    convert he.mul (((hf t h).const_mul Γ).const_sub M) using 1
    ring
  have mono : MonotoneOn b (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (Γ*t)*Γ*(M-v t))
      (convex_Icc _ _) (fun t h => (db t h).continuousAt.continuousWithinAt)
      (fun t h => (db t (interior_subset h)).hasDerivWithinAt)
      (fun t h => mul_nonneg (by positivity) (sub_nonneg.mpr (hv t (interior_subset h))))
  have bound := mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [b, mul_zero, Real.exp_zero, one_mul] at bound
  rw [Real.exp_neg, ← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Quantitative fast-polarisation estimate at T seconds. For drive
F = g E D with |F'| ≤ M, the omitted derivative dP = F − ΓP satisfies
an exponentially decaying initial term plus a tracking term at most
M/Γ. This bounds the residual in the equations, not the integrated
error in an entire laser trajectory. Constant drive allows M = 0. -/
theorem tracking (P F dF : ℝ → ℝ) (Γ M T : ℝ) (hg : 0 < Γ) (ht : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt P (F t-Γ*P t) t)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt F (dF t) t)
    (hv : ∀ t ∈ Icc 0 T, |dF t| ≤ M) :
    let r (t : ℝ) := F t-Γ*P t
    |r T| ≤ M/Γ + (|r 0|-M/Γ)*Real.exp (-(Γ*T)) := by
  let r (t : ℝ) := F t-Γ*P t
  have hr (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt r (dF t-Γ*r t) t :=
    (hf t h).sub ((hp t h).const_mul Γ)
  have pos := envelope r dF Γ M T hg ht hr (fun t h => (le_abs_self _).trans (hv t h))
  have neg := envelope (fun t => -r t) (fun t => -dF t) Γ M T hg ht
    (fun t h => by convert (hr t h).neg using 1; ring)
    (fun t h => (neg_le_abs _).trans (hv t h))
  change |r T| ≤ _
  rw [abs_le]
  have plus := mul_le_mul_of_nonneg_right (le_abs_self (r 0))
    (show 0 ≤ Γ*Real.exp (-(Γ*T)) by positivity)
  have minus := mul_le_mul_of_nonneg_right (neg_le_abs (r 0))
    (show 0 ≤ Γ*Real.exp (-(Γ*T)) by positivity)
  constructor <;> field_simp <;> linarith only [pos, neg, plus, minus]

/-- The Bloch disk is invariant under any real time-dependent resonant
drive. For nonnegative Lindblad rates the integrating factor times the
determinant of the density matrix cannot decrease. Thus physical initial
data keep nonnegative populations and a positive semidefinite state. -/
theorem physical (D P Ω : ℝ → ℝ) (u d h T : ℝ)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hh : 0 ≤ h) (ht : 0 ≤ T)
    (initial : D 0 ^ 2 + P 0 ^ 2 ≤ 1)
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt D (u-d-(u+d)*D t-Ω t*P t) t)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (Ω t*D t-((u+d)/2+h)*P t) t) :
    D T ^ 2 + P T ^ 2 ≤ 1 := by
  let b (t : ℝ) := Real.exp ((u+d)*t)*(1-(D t^2+P t^2))
  let f (t : ℝ) := Real.exp ((u+d)*t)*(u*(D t-1)^2+d*(D t+1)^2+2*h*P t^2)
  have db (t : ℝ) (hz : t ∈ Icc 0 T) : HasDerivAt b (f t) t := by
    have he := ((hasDerivAt_id' t).const_mul (u+d)).exp
    convert he.mul ((((hD t hz).pow 2).add ((hP t hz).pow 2)).const_sub 1) using 1
    unfold f
    norm_num
    ring
  have mono : MonotoneOn b (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc _ _)
      (fun t hz => (db t hz).continuousAt.continuousWithinAt)
      (fun t hz => (db t (interior_subset hz)).hasDerivWithinAt)
      (fun t _ => by unfold f; positivity)
  have bound := mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have b0 : 0 ≤ b 0 := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr initial)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (b0.trans bound) (Real.exp_pos _))

/-- A bright stationary state with physical populations. Rates are
u = 3, d = 1, h = 0, g = 2, k = 6, l = 1 and E = 2. Its normalised
pump and intensity are 3 and 2. -/
theorem bright_example :
    generator (2*2) 3 1 0 (state (1/6) (1/3)) = 0 ∧
    6*(1/3 : ℝ) - 1*2 = 0 ∧ (1/6 : ℝ)^2 + (1/3 : ℝ)^2 < 1 := by
  rw [bloch]
  refine ⟨?_, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end PhyslibElectromagnetism.Laser
