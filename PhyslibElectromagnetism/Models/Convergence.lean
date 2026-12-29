/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite-time convergence of the staggered vacuum Yee scheme

Take Eₓ = sin(kz) cos(ckt), Z₀Hᵧ = -cos(kz) sin(ckt) in V/m.
The ends are perfect conductors at nodes where sin(kz) vanishes.
With u = k Δz / 2 and S = c Δt / Δz, the edge and node differences
preserve this spatial mode. We compare amplitudes at integer electric
and half-integer magnetic times. All arithmetic is exact.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Cavity
open Real

/-- The two centred spatial differences used at an edge and a node,
respectively. The common factor in the amplitude updates is 2 S sin u. -/
theorem differences (z u : ℝ) :
    sin (z-u) - sin (z+u) = -2*sin u*cos z ∧
    cos (z-u) - cos (z+u) = 2*sin u*sin z := by
  rw [sin_sub, sin_add, cos_sub, cos_add]
  constructor <;> ring

/-- A modal step solves the physical Yee stencils at every edge and
interior node. Here z is the centre phase kz for the stencil in question.
At a wall with sin z = 0 the electric sample stays zero. -/
theorem stencil (z S u E H E' H' : ℝ)
    (faraday : H' - H = -(2*S*sin u)*E)
    (ampere : E' - E = 2*S*sin u*H') :
    H'*cos z = H*cos z + S*(E*sin (z-u) - E*sin (z+u)) ∧
    E'*sin z = E*sin z + S*(H'*cos (z-u) - H'*cos (z+u)) := by
  obtain ⟨he, hh⟩ := differences z u
  rw [← mul_sub, ← mul_sub, he, hh]
  constructor
  · linarith only [congrArg (fun r => r*cos z) faraday]
  · linarith only [congrArg (fun r => r*sin z) ampere]

/-- Modified energy for a single mode with dimensionless coupling a. -/
def Q (a x y : ℝ) := x^2+y^2-a*x*y

private theorem control (a x y : ℝ) (ha : |a| ≤ 1) :
    (|x|+|y|)^2 ≤ 4*Q a x y := by
  have h : a*x*y ≤ |x| * |y| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg x) ha) (abs_nonneg y)
  unfold Q
  nlinarith only [h, sq_abs x, sq_abs y, sq_nonneg (|x|-|y|)]

private theorem radius (a x y : ℝ) (ha : |a| ≤ 1) :
    |x|+|y| ≤ 2*√(Q a x y) ∧ (√(Q a x y))^2 = Q a x y := by
  have h := control a x y ha
  have he := Real.sq_sqrt (show 0 ≤ Q a x y by nlinarith [sq_nonneg (|x|+|y|)])
  exact ⟨by nlinarith [Real.sqrt_nonneg (Q a x y)], he⟩

/-- Work of two additive defects costs at most twice the larger defect
in square-root energy, uniformly for |a| ≤ 1. Zero defects conserve Q. -/
theorem step (a x y X Y f g d : ℝ) (ha : |a| ≤ 1) (hf : |f| ≤ d) (hg : |g| ≤ d)
    (hy : Y-y = g-a*x) (hx : X-x = f+a*Y) :
    √(Q a X Y) ≤ √(Q a x y) + 2*d := by
  have work : Q a X Y - Q a x y = (X+x)*f + (Y+y)*g := by
    have F : f = X-x-a*Y := by linarith
    have G : g = Y-y+a*x := by linarith
    rw [F,G]
    unfold Q
    ring
  have prod (p q v : ℝ) (hv : |v| ≤ d) : (p+q)*v ≤ (|p|+|q|)*d := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (abs_add_le _ _) hv (abs_nonneg _) (by positivity)
  obtain ⟨h₁,e₁⟩ := radius a x y ha
  obtain ⟨h₂,e₂⟩ := radius a X Y ha
  have hd := (abs_nonneg f).trans hf
  by_contra! bad
  have hp := mul_pos (sub_pos.mpr bad)
    (show 0 < √(Q a X Y) + √(Q a x y) by linarith [Real.sqrt_nonneg (Q a x y)])
  linarith only [hp, work, e₁, e₂, prod X x f hf, prod Y y g hg,
    mul_le_mul_of_nonneg_right h₁ hd, mul_le_mul_of_nonneg_right h₂ hd]

/-- Cubic consistency from the sine remainder, for 0 ≤ u ≤ 1/2 and
0 ≤ S ≤ 1. This range keeps the modal coupling within the energy bound. -/
theorem consistency (S u : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    |2*S*sin u| ≤ 1 ∧ |2*S*sin u - 2*sin (S*u)| ≤ u^3 := by
  have h := mul_le_of_le_one_left hu hs'
  have h0 := mul_nonneg hs hu
  have h1 := Real.abs_sub_sin_le u
  have h2 := Real.abs_sub_sin_le (S*u)
  rw [abs_of_nonneg hu, abs_le] at h1
  rw [abs_of_nonneg h0, abs_le] at h2
  have h3 := pow_le_pow_left₀ h0 h 3
  have h4 := mul_le_of_le_one_left (pow_nonneg hu 3) hs'
  constructor
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*S)]
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity : 0 ≤ 2*S)).trans
      (by rw [abs_of_nonneg hu]; linarith)
  · rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h1.1 hs,
      mul_le_mul_of_nonneg_left h1.2 hs, pow_nonneg hu 3]

private theorem exact_step (p v : ℝ) :
    -sin (p+2*v-v) - (-sin (p-v)) = -(2*sin v)*cos p ∧
    cos (p+2*v) - cos p = 2*sin v * (-sin (p+2*v-v)) := by
  rw [show p+2*v-v = p+v by ring, cos_sub_cos, show (p+2*v+p)/2 = p+v by ring,
    show (p+2*v-p)/2 = v by ring]
  constructor
  · rw [sin_add, sin_sub]; ring
  · ring

/-- Global error after n steps, with the exact half-time initial magnetic
field. E and H are the coefficients of sin(kz) and cos(kz) respectively,
H impedance-scaled. The bound is uniform in the Courant number in [0,1].
For example S = 1/2 and u = π/(2N) with N ≥ 4 describe the fundamental
of an N-interval cavity. -/
theorem global_error (S u : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) (E H : ℕ → ℝ)
    (e₀ : E 0 = 1) (h₀ : H 0 = sin (S*u))
    (faraday : ∀ j, H (j+1) - H j = -(2*S*sin u)*E j)
    (ampere : ∀ j, E (j+1) - E j = 2*S*sin u*H (j+1)) (n : ℕ) :
    |E n - cos (n*(2*(S*u)))| + |H n + sin (n*(2*(S*u))-S*u)| ≤ 4*n*u^3 := by
  obtain ⟨ha,hd⟩ := consistency S u hs hs' hu hu'
  let p (j : ℕ) : ℝ := j*(2*(S*u))
  let x (j : ℕ) := E j - cos (p j)
  let y (j : ℕ) := H j + sin (p j-S*u)
  suffices √(Q (2*S*sin u) (x n) (y n)) ≤ 2*n*u^3 by
    change |x n| + |y n| ≤ _
    linarith only [(radius _ (x n) (y n) ha).1, this]
  induction n with
  | zero => simp [Q,x,y,p,e₀,h₀]
  | succ n ih =>
    have hp : p (n+1) = p n + 2*(S*u) := by simp [p, add_mul]
    obtain ⟨hy,hx⟩ := exact_step (p n) (S*u)
    rw [← hp] at hy hx
    let D := 2*S*sin u - 2*sin (S*u)
    have small (w : ℝ) (hw : |w| ≤ 1) : |D*w| ≤ u^3 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hd
    have r := step _ (x n) (y n) (x (n+1)) (y (n+1)) _ _ _ ha
      (small (-sin (p (n+1)-S*u)) (by rw [abs_neg]; exact abs_sin_le_one _))
      (small (-cos (p n)) (by rw [abs_neg]; exact abs_cos_le_one _))
      (by unfold y x D; linarith only [hy, faraday n])
      (by unfold x y D; linarith only [hx, ampere n])
    rw [Nat.cast_succ]
    linarith only [ih,r]

/-- Second-order convergence on any fixed time horizon n u ≤ T.
At fixed positive Courant number and wave number this gives an explicit
mesh-independent constant times Δz², simultaneously for both fields. -/
theorem second_order (S u T : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) (E H : ℕ → ℝ)
    (e₀ : E 0 = 1) (h₀ : H 0 = sin (S*u))
    (faraday : ∀ j, H (j+1) - H j = -(2*S*sin u)*E j)
    (ampere : ∀ j, E (j+1) - E j = 2*S*sin u*H (j+1)) (n : ℕ) (time : n*u ≤ T) :
    |E n - cos (n*(2*(S*u)))| + |H n + sin (n*(2*(S*u))-S*u)| ≤ 4*T*u^2 := by
  apply (global_error S u hs hs' hu hu' E H e₀ h₀ faraday ampere n).trans
  linarith only [mul_le_mul_of_nonneg_right time (sq_nonneg u)]

end PhyslibElectromagnetism.Cavity
