/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Extraordinary refraction and zero-index transmission

Real, homogeneous relative parameters at one frequency, with no
loss or spatial dispersion. For exp(+iωt − ik·r) in the xz plane put
u = kₓ/k₀ and q = k_z/k₀. Scale the TM magnetic phasor to Z₀Hᵧ = 1 V/m
and write E = (p,0,−x) V/m. Then (x,0,p) is the Poynting vector in
units 1/(2 Z₀) W/m². No inference about energy density in a dispersive
negative-parameter material is needed. The uniaxial axis lies in the xz
plane. All angles are in radians.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Tensors
open Filter Topology

/-- With direction cosines s and t, rotation preserves the determinant
of the xz block of the relative permittivity. -/
theorem rotated_det (a b s t : ℝ) (unit : s^2 + t^2 = 1) :
    (a*t^2+b*s^2)*(a*s^2+b*t^2) - ((b-a)*s*t)^2 = a*b := by
  calc
    _ = a*b*(s^2+t^2)^2 := by ring
    _ = a*b := by rw [unit]; ring

/-- Eliminating the longitudinal field from the plane-wave curl equations
gives a shifted two-component eigenproblem. A, B and C are respectively
the xx, zz and xz entries of the symmetric electric tensor. -/
theorem elimination (A B C u q p x μ : ℝ) (hB : B ≠ 0)
    (dx : A*p-C*x = q) (dz : B*x-C*p = u) (curl : q*p+u*x = μ) :
    q + C*u/B = (A*B-C^2)/B*p ∧
    (q + C*u/B)*p = μ-u^2/B := by
  rw [← dx, ← dz, ← curl, ← dx, ← dz]
  constructor <;> field_simp <;> ring

/-- With perpendicular response a > 0, axial response b < 0 and μ > 0
there is a real forward TM solution for every real tangential u.
The transverse energy flux is opposite to every nonzero u. -/
theorem hyperbolic (a b μ u : ℝ) (ha : 0 < a) (hb : b < 0) (hm : 0 < μ) :
    ∃ q : ℝ, 0 < q/a ∧ q^2/a + u^2/b = μ ∧ (u ≠ 0 → u * (u/b) < 0) := by
  have h : 0 < μ-u^2/b := sub_pos.mpr
    (lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hb.le) hm)
  refine ⟨Real.sqrt (a*(μ-u^2/b)), div_pos (Real.sqrt_pos.mpr (mul_pos ha h)) ha, ?_, ?_⟩
  · rw [Real.sq_sqrt (mul_pos ha h).le, mul_div_cancel_left₀ _ ha.ne']
    ring
  · intro hu
    rw [← mul_div_assoc, ← sq]
    exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hb

/-- For a real lossless normal mode with q² = ε μ, the squared
transmission denominator exceeds the squared reflection numerator by
four. The formulation includes q = 0 without dividing by q. Here
K is vacuum wave number times slab thickness. -/
theorem slab_balance (ε μ q K : ℝ) (dispersion : q^2 = ε*μ) :
    (2*Real.cos (q*K))^2 + ((ε+μ)*K*Real.sinc (q*K))^2 =
    4 + ((ε-μ)*K*Real.sinc (q*K))^2 := by
  have h : q*K*Real.sinc (q*K) = Real.sin (q*K) := by
    by_cases hz : q*K = 0
    · simp [hz]
    rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
  have hs := Real.sin_sq_add_cos_sq (q*K)
  rw [← h, mul_pow, mul_pow, dispersion] at hs
  linear_combination 4*hs

/-- Normal-incidence power transmission of the real lossless slab
between vacuum ports, expressed using its vacuum electrical length K. -/
def power (ε μ q K : ℝ) : ℝ :=
  4/(4 + ((ε-μ)*K*Real.sinc (q*K))^2)

/-- Along any real propagating path with ε and q tending to zero and μ
tending to m, the finite slab has a unique power limit. For an electric
zero alone (m = 1) reflection persists. For a double zero (m = 0)
transmission tends to one, independently of the impedance ratio. -/
theorem zero_limit (ε μ q : ℝ → ℝ) (m K : ℝ)
    (he : Tendsto ε (𝓝 0) (𝓝 0)) (hm : Tendsto μ (𝓝 0) (𝓝 m))
    (hq : Tendsto q (𝓝 0) (𝓝 0)) :
    Tendsto (fun t => power (ε t) (μ t) (q t) K) (𝓝 0) (𝓝 (4/(4+(m*K)^2))) := by
  have hs : Tendsto (fun t => Real.sinc (q t*K)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto (0*K)).comp (hq.mul_const K)
  have hn : Tendsto (fun t => (ε t-μ t)*K*Real.sinc (q t*K)) (𝓝 0) (𝓝 (-(m*K))) := by
    simpa using (((he.sub hm).mul_const K).mul hs)
  have hd : Tendsto (fun t => 4+((ε t-μ t)*K*Real.sinc (q t*K))^2)
      (𝓝 0) (𝓝 (4+(m*K)^2)) := by
    simpa using (hn.pow 2).const_add 4
  exact tendsto_const_nhds.div hd (by positivity)

end PhyslibElectromagnetism.Tensors
