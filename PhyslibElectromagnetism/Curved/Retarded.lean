/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RadiationReaction
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Retarded point-charge field from the Liénard–Wiechert potential

Choose a fixed inertial Cartesian basis at the observation event, with the
emission event instantaneously at rest and the first spatial axis pointing
from the charge to the observer. The acceleration has components
α(z,−√(1−z²),0) in these axes. The axes remain fixed during differentiation.
Use signature (−,+,+,+), c = 1 and Gaussian charge.

The point-charge potential is an input. The implicit function theorem gives
a differentiable local retarded-time branch from a C¹ source curve and
positive null radius. Its gradient follows from the cone constraint. For
example a static charge at the origin has retarded time t−r for r > 0.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadiationReaction

open Slice Fluid Filter
open scoped SpaceTime Topology

local notation "R₁" => (space 0)
local notation "Θ₂" => (space 1)

/-- Separation of observation x from the source worldline Y at the
proper time τ(x) of emission. -/
def separation (Y : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3) (i : Idx) :=
  x i - Y (τ x) i

/-- Retarded distance −u·(x−Y). -/
def distance (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3) :=
  -mink (u (τ x)) (separation Y τ x)

/-- The Liénard–Wiechert covector potential q uᵢ / R. -/
def lienardWiechert (q : ℝ) (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (i : Idx) :=
  (if i = time then -q else q) * u (τ x) i / distance Y u τ x

/-- Acceleration in the fixed radiation basis. -/
def acceleration (α z : ℝ) (i : Idx) :=
  if i = R₁ then α*z else if i = Θ₂ then -α * Real.sqrt (1-z^2) else 0

/-- Local data on a differentiable branch of the future null cone.
Here R > 0 is the rest-frame radius and z the polar direction cosine. -/
structure Emission (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (R α z : ℝ) : Prop where
  positive : 0 < R
  polar : z ∈ Set.Icc (-1) 1
  smooth : DifferentiableAt ℝ τ x
  cone : ∀ᶠ y in 𝓝 x, mink (separation Y τ y) (separation Y τ y) = 0
  ray : ∀ j, separation Y τ x j = if j = time ∨ j = R₁ then R else 0
  comoving : u (τ x) = rest
  velocity : ∀ j, HasDerivAt (fun s => Y s j) (u (τ x) j) (τ x)
  accel : ∀ j, HasDerivAt (fun s => u s j) (acceleration α z j) (τ x)

variable {Y u : ℝ → Form} {τ : SpaceTime 3 → ℝ} {x : SpaceTime 3} {R α z : ℝ}

private theorem inner_coords (v w : Form) :
    mink v w = -(v time * w time) + v R₁ * w R₁ + v Θ₂ * w Θ₂ +
      v (space 2) * w (space 2) := by
  simp only [mink, Charged.pair, eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, time, space]
  ring

private theorem inner_diff {v w : SpaceTime 3 → Form}
    (hv : ∀ j, DifferentiableAt ℝ (fun y => v y j) x)
    (hw : ∀ j, DifferentiableAt ℝ (fun y => w y j) x) :
    DifferentiableAt ℝ (fun y => mink (v y) (w y)) x := by
  simp_rw [inner_coords]
  fun_prop

private theorem inner_partial (i : Idx) {v w : SpaceTime 3 → Form}
    (hv : ∀ j, DifferentiableAt ℝ (fun y => v y j) x)
    (hw : ∀ j, DifferentiableAt ℝ (fun y => w y j) x) :
    ∂_ i (fun y => mink (v y) (w y)) x =
      mink (fun j => ∂_ i (fun y => v y j) x) (w x) +
      mink (v x) (fun j => ∂_ i (fun y => w y j) x) := by
  simp only [inner_coords]
  simp (disch := fun_prop) only [SpaceTime.deriv_add_at, SpaceTime.deriv_neg_at,
    SpaceTime.deriv_mul_at]
  ring

private theorem partial_comp (i : Idx) {f : ℝ → ℝ} {c : ℝ}
    (ht : DifferentiableAt ℝ τ x) (hf : HasDerivAt f c (τ x)) :
    ∂_ i (fun y => f (τ y)) x = c * ∂_ i τ x := by
  have h := hf.comp_hasFDerivAt x ht.hasFDerivAt
  change ∂_ i (f ∘ τ) x = _
  simp [SpaceTime.deriv_eq, h.fderiv]

private theorem sep_diff (h : Emission Y u τ x R α z) (j : Idx) :
    DifferentiableAt ℝ (fun y => separation Y τ y j) x :=
  (SpaceTime.differentiableAt_coord j x).sub ((h.velocity j).differentiableAt.comp x h.smooth)

private theorem vel_diff (h : Emission Y u τ x R α z) (j : Idx) :
    DifferentiableAt ℝ (fun y => u (τ y) j) x :=
  (h.accel j).differentiableAt.comp x h.smooth

private theorem sep_partial (h : Emission Y u τ x R α z) (i j : Idx) :
    ∂_ i (fun y => separation Y τ y j) x =
      (if i = j then 1 else 0) - rest j * ∂_ i τ x := by
  unfold separation
  rw [SpaceTime.deriv_sub_at i (SpaceTime.differentiableAt_coord j x)
    (show DifferentiableAt ℝ (fun y => Y (τ y) j) x from
      (h.velocity j).differentiableAt.comp x h.smooth)]
  rw [SpaceTime.deriv_apply_self, partial_comp i h.smooth (h.velocity j), h.comoving]

/-- The gradient of the retarded proper time is dt−dr in the instantaneous
rest frame. It follows by differentiating the local null-cone constraint. -/
theorem retarded_gradient (h : Emission Y u τ x R α z) (i : Idx) :
    ∂_ i τ x = (if i = time then 1 else 0) - (if i = R₁ then 1 else 0) := by
  have hn : ∂_ i (fun y => mink (separation Y τ y) (separation Y τ y)) x = 0 :=
    (SpaceTime.deriv_congr_nhds i (g := fun _ => 0) h.cone).trans
      (SpaceTime.deriv_const_at i 0 x)
  rw [inner_partial i (v := separation Y τ) (w := separation Y τ) (sep_diff h) (sep_diff h)] at hn
  simp only [inner_coords, sep_partial h, h.ray] at hn
  simp [rest, time, space] at hn
  apply mul_right_cancel₀ h.positive.ne'
  unfold time space
  rw [show (if i = R₁ then R else 0) = (if i = R₁ then 1 else 0) * R by simp [ite_mul]] at hn
  linear_combination (1/2 : ℝ) * hn

/-- The invariant retarded distance at rest equals the positive ray radius. -/
theorem distance_eq (h : Emission Y u τ x R α z) : distance Y u τ x = R := by
  simp only [distance, inner_coords, h.comoving, h.ray]
  simp [rest, time, space]

private theorem distance_diff (h : Emission Y u τ x R α z) :
    DifferentiableAt ℝ (distance Y u τ) x :=
  (inner_diff (v := fun y => u (τ y)) (w := separation Y τ) (vel_diff h) (sep_diff h)).neg

/-- The derivative of the retarded distance retains the source acceleration.
This term cancels the longitudinal radiation field. -/
theorem distance_partial (h : Emission Y u τ x R α z) (i : Idx) :
    ∂_ i (distance Y u τ) x =
      (if i = R₁ then 1 else 0) - R * α * z * ∂_ i τ x := by
  unfold distance
  rw [SpaceTime.deriv_neg_at, inner_partial i (v := fun y => u (τ y))
    (w := separation Y τ) (vel_diff h) (sep_diff h)]
  simp only [inner_coords, sep_partial h, fun j => partial_comp i h.smooth (h.accel j),
    h.comoving, h.ray, retarded_gradient h i]
  simp [rest, acceleration, time, space]
  ring

private theorem potential_partial (h : Emission Y u τ x R α z) (q : ℝ) (i j : Idx) :
    ∂_ i (fun y => lienardWiechert q Y u τ y j) x =
      ((if j = time then -q else q) * (acceleration α z j * ∂_ i τ x) * R -
        (if j = time then -q else q) * rest j *
          ((if i = R₁ then 1 else 0) - R * α * z * ∂_ i τ x)) / R^2 := by
  unfold lienardWiechert
  rw [SpaceTime.deriv_div_at i ((vel_diff h j).const_mul _) (distance_diff h)
    ((distance_eq h).trans_ne h.positive.ne')]
  rw [SpaceTime.deriv_const_mul_at i _ (vel_diff h j), partial_comp i h.smooth (h.accel j),
    h.comoving, distance_eq h, distance_partial h i]

/-- The Liénard–Wiechert potential differentiates to the full retarded
field, including the Coulomb term, with no radiation-zone limit. -/
theorem field_eq (h : Emission Y u τ x R α z) (q : ℝ) :
    field (lienardWiechert q Y u τ) x = retarded q α R z := by
  funext i j
  simp only [field, curl, potential_partial h, retarded_gradient h]
  have hr := h.positive.ne'
  fin_cases i <;> fin_cases j <;> simp [rest, acceleration, retarded, time, space] <;>
    field_simp <;> ring

private def coneFn (Y : ℝ → Form) (p : SpaceTime 3 × ℝ) :=
  let v := fun j => p.1 j - Y p.2 j
  mink v v

private theorem cone_diff {s : ℝ} (h : ∀ j, ContDiffAt ℝ 1 (fun l => Y l j) s) :
    ContDiffAt ℝ 1 (coneFn Y) (x,s) := by
  have hc (i : Idx) : ContDiffAt ℝ 1
      (fun p : SpaceTime 3 × ℝ => p.1 i - Y p.2 i) (x,s) :=
    ((SpaceTime.contDiffAt_coord i 1 x).comp (x,s) contDiffAt_fst).sub
      ((h i).comp (x,s) contDiffAt_snd)
  unfold coneFn
  simp only [inner_coords]
  exact ((((hc time).mul (hc time)).neg.add ((hc R₁).mul (hc R₁))).add
    ((hc Θ₂).mul (hc Θ₂))).add ((hc (space 2)).mul (hc (space 2)))

private theorem cone_rate {s : ℝ}
    (h : ∀ i, HasDerivAt (fun l => Y l i) (rest i) s)
    (hr : ∀ i, x i - Y s i = if i = time ∨ i = R₁ then R else 0) :
    HasDerivAt (fun l => coneFn Y (x,l)) (2*R) s := by
  have d (i : Idx) := (h i).const_sub (x i)
  have dd (i : Idx) := (d i).mul (d i)
  simp only [coneFn, inner_coords]
  apply (((((dd time).neg).add (dd R₁)).add (dd Θ₂)).add (dd (space 2))).congr_deriv
  simp only [hr]
  simp [rest, time, space]
  ring

private theorem invertible_real {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (r : ℝ) : L r = r * L 1 := by
    simpa using L.map_smul r (1 : ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [he]
    field_simp
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [he]
    field_simp

/-- Existence and local uniqueness of the retarded-time branch. A C¹
worldline suffices, since the derivative of the cone constraint with respect
to emission time is 2R at rest. The velocity must also have the specified
acceleration at the emission event. No global uniqueness is asserted. -/
theorem emission_exists {s : ℝ} (hR : 0 < R) (hz : z ∈ Set.Icc (-1) 1)
    (hY : ∀ i, ContDiffAt ℝ 1 (fun l => Y l i) s)
    (hr : ∀ i, x i - Y s i = if i = time ∨ i = R₁ then R else 0)
    (hu : u s = rest)
    (hv : ∀ i, HasDerivAt (fun l => Y l i) (u s i) s)
    (ha : ∀ i, HasDerivAt (fun l => u l i) (acceleration α z i) s) :
    ∃ τ : SpaceTime 3 → ℝ, Emission Y u τ x R α z ∧ τ x = s ∧
      ∀ᶠ p : SpaceTime 3 × ℝ in 𝓝 (x,s),
        (mink (fun i => p.1 i - Y p.2 i) (fun i => p.1 i - Y p.2 i) = 0 ↔ τ p.1 = p.2) := by
  have hd := (cone_diff (x := x) hY).hasStrictFDerivAt_fderiv one_ne_zero
  have hz0 : coneFn Y (x,s) = 0 := by
    simp only [coneFn, inner_coords, hr]
    simp [time, space]
  have hinv : ((fderiv ℝ (coneFn Y) (x,s)).comp
      (ContinuousLinearMap.inr ℝ (SpaceTime 3) ℝ)).IsInvertible := by
    have h := (hd.hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)).hasDerivAt
    have ht := cone_rate (by rw [hu] at hv; exact hv) hr
    apply invertible_real
    exact (h.unique ht).trans_ne (by positivity)
  let τ := hd.implicitFunctionOfProdDomain hinv
  have he : ∀ᶠ p : SpaceTime 3 × ℝ in 𝓝 (x,s), coneFn Y p = 0 ↔ τ p.1 = p.2 := by
    simpa only [hz0, τ] using hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have ht : τ x = s := he.self_of_nhds.mp hz0
  have hc : ∀ᶠ y in 𝓝 x, coneFn Y (y, τ y) = 0 := by
    simpa only [hz0, τ] using hd.eventually_apply_implicitFunctionOfProdDomain hinv
  refine ⟨τ, ⟨hR, hz, (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).differentiableAt,
    hc, ?_, ?_, ?_, ?_⟩, ht, he⟩
  · simpa only [separation, ht] using hr
  · rwa [ht]
  · rwa [ht]
  · rwa [ht]

/-- Direct angular power law for the differentiated potential at the
observation event. -/
theorem potential_flux (h : Emission Y u τ x R α z) (q : ℝ) :
    2 * Real.pi * R^2 *
      (-stress eta eta (field (lienardWiechert q Y u τ) x) time R₁) =
      q^2 * α^2 / 2 * (1-z^2) := by
  rw [field_eq h]
  exact angular_flux q α h.positive h.polar

/-- Integrating the stress of the Liénard–Wiechert potentials gives the
Larmor law. Each z uses inertial axes aligned with its own ray and the same
proper acceleration magnitude α. Values outside the polar interval do
not enter the integral. -/
theorem potential_larmor (q : ℝ) {Y u : ℝ → ℝ → Form}
    {τ : ℝ → SpaceTime 3 → ℝ} {x : ℝ → SpaceTime 3}
    (h : ∀ z ∈ Set.Icc (-1) 1, Emission (Y z) (u z) (τ z) (x z) R α z) :
    (∫ z in (-1 : ℝ)..1, 2 * Real.pi * R^2 *
      (-stress eta eta (field (lienardWiechert q (Y z) (u z) (τ z)) (x z)) time R₁)) =
      coefficient q * α^2 := by
  rw [← larmor q α (h 0 (by constructor <;> norm_num)).positive]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  intro z hz
  dsimp
  rw [field_eq (h z hz)]
  rfl

/-- Liénard power in an arbitrary inertial frame. Here v is the lab
three-velocity sampled along proper time and w = dv/dt is the coordinate
acceleration at the event. The factor γ = dt/dτ enters both the velocity
and its derivative. The formula includes longitudinal and transverse
acceleration, and needs no division by the speed. -/
theorem lienard_power (q : ℝ) {v : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    {u a : ℝ → Form} {t : ℝ} (h : ProperAt u a t)
    (hv : ∀ᶠ s in 𝓝 t, ∀ i, u s (space i) = u s time * v s i)
    (hw : ∀ i, HasDerivAt (fun s => v s i) (u t time * w i) t) :
    power q (a t) = coefficient q *
      (u t time ^ 4 * (∑ i, w i ^ 2) + u t time ^ 6 * (∑ i, v t i * w i)^2) := by
  have ho := acceleration_orthogonal h
  unfold ProperAt at h
  obtain ⟨_, hu, hd⟩ := h.self_of_nhds
  let γ := u t time
  let V := ∑ i, v t i ^ 2
  let W := ∑ i, w i ^ 2
  let C := ∑ i, v t i * w i
  have ha (i : Fin 3) : a t (space i) = a t time * v t i + γ^2 * w i := by
    have hh : HasDerivAt (fun s => u s (space i))
        (a t time * v t i + u t time * (u t time * w i)) t :=
      ((hd time).mul (hw i)).congr_of_eventuallyEq (hv.mono fun s hs => hs i)
    rw [(hd (space i)).unique hh]
    dsimp [γ]
    ring
  have hN : -γ^2 + γ^2 * V = -1 := by
    rw [← hu]
    simp only [inner_coords, hv.self_of_nhds, γ, V, Fin.sum_univ_three]
    ring
  have hP : -γ * a t time + γ * a t time * V + γ^3 * C = 0 := by
    rw [← ho]
    simp only [inner_coords, hv.self_of_nhds, ha, γ, V, C, Fin.sum_univ_three]
    ring
  have hA : a t time = γ^4 * C := by
    linear_combination (a t time) * hN - γ * hP
  have hM : mink (a t) (a t) = -(a t time)^2 + (a t time)^2 * V +
      2 * a t time * γ^2 * C + γ^4 * W := by
    simp only [inner_coords, ha, V, C, W, Fin.sum_univ_three]
    ring
  change coefficient q * mink (a t) (a t) = coefficient q * (γ^4 * W + γ^6 * C^2)
  rw [hM, hA]
  congr 1
  linear_combination γ^6 * C^2 * hN

end PhyslibElectromagnetism.Curved.RadiationReaction
