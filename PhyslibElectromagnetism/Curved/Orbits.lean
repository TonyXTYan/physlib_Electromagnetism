/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Charged test particles in Kerr–Newman

In geometric units with signature (−,+,+,+), use Boyer–Lindquist coordinates
away from the axis, the horizons and Σ = 0. For instance a = 0, M = Q = 1,
r = 2 and θ = π/2 give a regular point. M,a,Q describe the spacetime and q
is the particle charge. The canonical momenta are (−E,pᵣ,pθ,L), with E,L
constant by stationarity and axial symmetry. The potential is
A = −Qr/Σ (dt − a sin²θ dφ). No radiation reaction or self-field is included.

We use the inverse metric and conventions of SRKitChecks.Kerr and
GRKitChecks.Kerr (Tony Yan, MIT). Their neutral geodesic calculation
leaves open the cancellation of the two θ-dependent momentum shifts.
Here the starting Hamiltonian is the full inverse-metric contraction
of p−qA. All results specialise to the neutral case when q = 0.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Orbits

open Real Set Filter
open scoped Topology

/-- Radial metric factor Δ, in length squared. -/
def delta (M a Q r : ℝ) := r^2 - 2*M*r + a^2 + Q^2

/-- Angular and radial metric factor Σ, in length squared. -/
def sigma (a r θ : ℝ) := r^2 + a^2 * cos θ ^ 2

/-- Twice the minimally coupled Hamiltonian. The kinetic energy covector
component is −e and the kinetic azimuthal momentum is l. -/
def ham (M a Q q E L r pr θ p : ℝ) :=
  let D := delta M a Q r
  let S := sigma a r θ
  let B := r^2 + a^2
  let s := sin θ
  let e := E - q * Q * r / S
  let l := L - a * s^2 * (q * Q * r / S)
  let tt := -(B^2 - a^2 * D * s^2) / (S*D)
  let tp := -a * (2*M*r - Q^2) / (S*D)
  let pp := (D - a^2 * s^2) / (S*D*s^2)
  tt * e^2 + 2 * tp * (-e*l) + pp * l^2 + D / S * pr^2 + p^2 / S

/-- Radial momentum combination, including the particle charge term. -/
def radial (a Q q E L r : ℝ) := E * (r^2 + a^2) - a*L - q*Q*r

/-- Angular part independent of the two charges. -/
def angular (a E L θ : ℝ) := (a*E*sin θ - L / sin θ)^2

private theorem squares (D S B a s e l pr p : ℝ) (hd : D ≠ 0) (hS : S ≠ 0)
    (hs : s ≠ 0) :
    S * (-(B^2 - a^2 * D * s^2) / (S*D) * e^2 +
      2 * (-a * (B-D) / (S*D)) * (-e*l) +
      (D - a^2 * s^2) / (S*D*s^2) * l^2 + D / S * pr^2 + p^2 / S) =
      D * pr^2 - (e*B - a*l)^2 / D + (p^2 + (a*e*s - l/s)^2) := by
  field_simp
  ring

variable {M a Q q E L r pr θ p μ2 : ℝ}

/-- Minimal coupling shifts only the radial square. No expansion in
charge or spin is used. Assumes a regular Boyer–Lindquist chart. -/
theorem separation (hs : sin θ ≠ 0) (hS : sigma a r θ ≠ 0)
    (hd : delta M a Q r ≠ 0) :
    sigma a r θ * ham M a Q q E L r pr θ p =
      delta M a Q r * pr^2 - radial a Q q E L r ^ 2 / delta M a Q r +
      (p^2 + angular a E L θ) := by
  let k := q*Q*r / sigma a r θ
  have hB : r^2 + a^2 - a^2 * sin θ ^ 2 = sigma a r θ := by
    unfold sigma
    linear_combination -(a^2) * sin_sq_add_cos_sq θ
  have he : (E-k) * (r^2+a^2) - a*(L-a*sin θ ^ 2*k) = radial a Q q E L r := by
    unfold radial
    have hk : k * sigma a r θ = q*Q*r := div_mul_cancel₀ _ hS
    linear_combination -k * hB - hk
  have hl : a*(E-k)*sin θ - (L-a*sin θ ^ 2*k)/sin θ = a*E*sin θ-L/sin θ := by
    field_simp
    ring
  have hf : 2*M*r-Q^2 = r^2+a^2 - delta M a Q r := by unfold delta; ring
  dsimp only [ham]
  rw [hf, squares _ _ _ _ _ _ _ _ _ hd hS hs, he, hl]
  rfl

/-- Carter separation constant K, equal to the convention 𝒬+(L−aE)². -/
def carter (a E L μ2 θ p : ℝ) :=
  p^2 + angular a E L θ + μ2 * a^2 * cos θ ^ 2

/-- Exact charged radial and polar potentials on the mass shell 2H = −μ².
The respective left sides are squared Mino-time velocities. -/
theorem potentials (hs : sin θ ≠ 0) (hS : sigma a r θ ≠ 0)
    (hd : delta M a Q r ≠ 0) (hm : ham M a Q q E L r pr θ p = -μ2) :
    let K := carter a E L μ2 θ p
    (delta M a Q r * pr)^2 =
        radial a Q q E L r ^ 2 - delta M a Q r * (μ2 * r^2 + K) ∧
      p^2 = K - angular a E L θ - μ2 * a^2 * cos θ ^ 2 := by
  have h := separation (q := q) (E := E) (L := L) (pr := pr) (p := p) hs hS hd
  rw [hm, sigma] at h
  dsimp only [carter]
  constructor
  · field_simp at h
    linear_combination -h
  · ring

private theorem div_form (hs : sin θ ≠ 0) (hS : sigma a r θ ≠ 0)
    (hd : delta M a Q r ≠ 0) :
    ham M a Q q E L r pr θ p =
      (delta M a Q r * pr^2 - radial a Q q E L r ^ 2 / delta M a Q r +
       (p^2 + angular a E L θ)) / sigma a r θ := by
  rw [eq_div_iff hS, mul_comm]
  exact separation hs hS hd

/-- Hamilton's angular velocity from the full charged Hamiltonian. -/
theorem polar_velocity (hs : sin θ ≠ 0) (hS : sigma a r θ ≠ 0)
    (hd : delta M a Q r ≠ 0) :
    deriv (ham M a Q q E L r pr θ) p / 2 = p / sigma a r θ := by
  let N := delta M a Q r * pr^2 - radial a Q q E L r ^ 2 / delta M a Q r
  have H : ham M a Q q E L r pr θ = fun x => (N + (x^2 + angular a E L θ)) / sigma a r θ :=
    funext fun _ => div_form hs hS hd
  have dh := ((((hasDerivAt_id' p).pow 2).add_const (angular a E L θ)).const_add N).div_const
    (sigma a r θ)
  simp only [Pi.pow_apply] at dh
  rw [H, dh.deriv]
  push_cast
  ring

/-- The Carter quantity has zero derivative for any orbit on the given mass
shell obeying the two polar Hamilton equations. The radial variables may
evolve freely subject to the shell. No division by pθ at a turn is needed. -/
theorem carter_deriv {u v : ℝ → ℝ} {t : ℝ}
    (hs : sin (u t) ≠ 0) (hS : sigma a r (u t) ≠ 0)
    (hd : delta M a Q r ≠ 0) (hm : ham M a Q q E L r pr (u t) (v t) = -μ2)
    (hu : HasDerivAt u (deriv (ham M a Q q E L r pr (u t)) (v t) / 2) t)
    (hv : HasDerivAt v (-(deriv (fun θ => ham M a Q q E L r pr θ (v t)) (u t)) / 2) t) :
    HasDerivAt (fun s => carter a E L μ2 (u s) (v s)) 0 t := by
  rw [polar_velocity hs hS hd] at hu
  let N := delta M a Q r * pr^2 - radial a Q q E L r ^ 2 / delta M a Q r
  let S := sigma a r
  let W := angular a E L
  have dW : HasDerivAt W (deriv W (u t)) (u t) := by
    apply DifferentiableAt.hasDerivAt
    unfold W angular
    fun_prop (disch := assumption)
  have dS : HasDerivAt S (deriv S (u t)) (u t) := by
    apply DifferentiableAt.hasDerivAt
    unfold S sigma
    fun_prop
  have dn := (dW.const_add (v t ^ 2)).const_add N
  have H : N + (v t ^ 2 + W (u t)) = sigma a r (u t) * -μ2 :=
    (separation hs hS hd).symm.trans (by rw [hm])
  have dH : HasDerivAt (fun θ => ham M a Q q E L r pr θ (v t))
      ((deriv W (u t) + μ2 * deriv S (u t)) / sigma a r (u t)) (u t) := by
    apply ((dn.div dS hS).congr_of_eventuallyEq _).congr_deriv
    · rw [H]
      change (_ * sigma a r (u t) - _) / sigma a r (u t) ^ 2 = _
      field_simp
      ring
    · filter_upwards [(Real.hasDerivAt_sin (u t)).continuousAt.eventually_ne hs,
        dS.continuousAt.eventually_ne hS] with θ h1 h2
      exact div_form h1 h2 hd
  rw [dH.deriv] at hv
  have dc := ((hv.pow 2).add (dW.comp t hu)).add
    (((dS.comp t hu).sub_const (r^2)).const_mul μ2)
  have f : (fun s => carter a E L μ2 (u s) (v s)) =
      fun s => (v s ^ 2 + W (u s)) + μ2 * (S (u s) - r^2) := by
    ext s
    unfold carter W S sigma
    ring
  rw [f]
  apply dc.congr_deriv
  push_cast
  ring

/-- Carter's separation constant agrees at both ends of any regular
affine interval on the fixed mass shell with canonical E and L constant.
The polar equations use partial derivatives of the original Hamiltonian. -/
theorem carter_constant {u v R P : ℝ → ℝ} {t T : ℝ} (hT : t ≤ T)
    (h : ∀ s ∈ Icc t T, sin (u s) ≠ 0 ∧ sigma a (R s) (u s) ≠ 0 ∧
      delta M a Q (R s) ≠ 0 ∧ ham M a Q q E L (R s) (P s) (u s) (v s) = -μ2 ∧
      HasDerivAt u (deriv (ham M a Q q E L (R s) (P s) (u s)) (v s) / 2) s ∧
      HasDerivAt v (-(deriv (fun θ => ham M a Q q E L (R s) (P s) θ (v s)) (u s)) / 2) s) :
    carter a E L μ2 (u T) (v T) = carter a E L μ2 (u t) (v t) := by
  have dh : ∀ s ∈ Icc t T, HasDerivAt (fun l => carter a E L μ2 (u l) (v l)) 0 s := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h s hs
    exact carter_deriv h1 h2 h3 h4 h5 h6
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (f' := fun _ => 0) (fun s hs => (dh s hs).hasDerivWithinAt)
    (fun _ _ => by simp) T (right_mem_Icc.mpr hT)

end PhyslibElectromagnetism.Curved.Orbits
