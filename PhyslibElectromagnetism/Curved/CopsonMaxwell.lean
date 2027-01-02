/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Copson
public import PhyslibElectromagnetism.Curved.Scattering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The off-centre static Maxwell solution

Use the Schwarzschild metric from Physlib in (t,r,θ,φ), signature
(−,+,+,+), with G = c = 1 and Gaussian charge q. A static point charge
is at r = b, θ = 0. Away from the polar axes this file verifies both
four-dimensional vacuum Maxwell laws directly for the potential.
The coefficient c of the homogeneous electric mode is arbitrary.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson
open GeneralRelativity.Metrics.Spherical Filter
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)
local notation "F₃" => (Sum.inr 2 : Idx)

variable {x : SpaceTime 3} {M b r z : ℝ}

/-- Covector potential A = −Φ dt in Schwarzschild coordinates. -/
def potential (M b q c : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = T₀ then -scalar M b q c (radius x) (Real.cos (polar x)) else 0

/-- A purely electric two-form encoded by its rt and θt components. -/
def electric (E B : ℝ) (i j : Idx) : ℝ :=
  (if j = T₀ then if i = R₁ then E else if i = P₂ then B else 0 else 0) -
  (if i = T₀ then if j = R₁ then E else if j = P₂ then B else 0 else 0)

/-- On a Schwarzschild exterior with positive sine of the polar angle
the separation is strictly positive, even on the sphere r = b. -/
theorem regular_square (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < radius x)
    (hs : 0 < Real.sin (polar x)) :
    0 < square M b (radius x) (Real.cos (polar x)) := by
  apply positive hm hb hr (Real.cos_le_one _) (Or.inr ?_)
  nlinarith [Real.sin_sq_add_cos_sq (polar x), sq_pos_of_pos hs]

private theorem smooth (q c : ℝ) (hr : radius x ≠ 0)
    (hd : 0 < square M b (radius x) (Real.cos (polar x))) :
    ContDiffAt ℝ 2 (fun y => scalar M b q c (radius y) (Real.cos (polar y))) x := by
  have hR := SpaceTime.contDiffAt_coord R₁ 2 x
  have hZ := (SpaceTime.contDiffAt_coord P₂ 2 x).cos
  have hS : ContDiffAt ℝ 2
      (fun y : SpaceTime 3 => square M b (radius y) (Real.cos (polar y))) x :=
    ((((hR.sub contDiffAt_const).pow 2).add contDiffAt_const).sub
      (((contDiffAt_const.mul (hR.sub contDiffAt_const)).mul contDiffAt_const).mul hZ)).sub
      (contDiffAt_const.mul (contDiffAt_const.sub (hZ.pow 2)))
  have hN : ContDiffAt ℝ 2
      (fun y : SpaceTime 3 => N M b (radius y) (Real.cos (polar y))) x :=
    ((hR.sub contDiffAt_const).mul contDiffAt_const).sub (contDiffAt_const.mul hZ)
  exact contDiffAt_const.mul
    (((hN.div (hS.sqrt hd.ne') (D_ne hd)).add contDiffAt_const).div hR hr)

/-- Bianchi identity for the electrostatic potential, including the
coordinate axis away from the singular point. -/
theorem homogeneous (q c : ℝ) (hr : radius x ≠ 0)
    (hd : 0 < square M b (radius x) (Real.cos (polar x))) :
    closed (field (potential M b q c)) x := by
  apply bianchi
  intro i
  by_cases h : i = T₀
  · simpa only [potential, h, ite_true] using (smooth q c hr hd).neg
  · simp [potential, h, contDiffAt_const]

/-- The radial and polar components follow by differentiating −Φ. -/
theorem field_eq (q c : ℝ) (hr : radius x ≠ 0)
    (hd : 0 < square M b (radius x) (Real.cos (polar x))) :
    field (potential M b q c) x =
      electric (radial M b q c (radius x) (Real.cos (polar x)) / radius x ^ 2)
        (q/b * (((radius x-2*M)*(b*(b-2*M))) / D M b (radius x) (Real.cos (polar x)) ^ 3) *
          Real.sin (polar x)) := by
  let V (r θ : ℝ) := scalar M b q c r (Real.cos θ)
  have hV : DifferentiableAt ℝ (fun y : SpaceTime 3 => V (radius y) (polar y)) x :=
    (smooth q c hr hd).differentiableAt (by decide)
  have hz := (scalar_z q c hd hr).comp (polar x) (Real.hasDerivAt_cos (polar x))
  have dp (i j : Idx) : ∂_ i (fun y => potential M b q c y j) x =
      if j = T₀ then
        if i = R₁ then radial M b q c (radius x) (Real.cos (polar x)) / radius x ^ 2
        else if i = P₂ then q/b * (((radius x-2*M)*(b*(b-2*M))) /
          D M b (radius x) (Real.cos (polar x)) ^ 3) * Real.sin (polar x)
        else 0
      else 0 := by
    by_cases hj : j = T₀
    · simp only [potential, hj, ite_true, SpaceTime.deriv_neg_at]
      change -(∂_ i (fun y : SpaceTime 3 => V (y R₁) (y P₂)) x) = _
      rw [SpaceTime.deriv_comp_coord_pair V R₁ P₂ x (by decide) hV]
      have he : (fun t => V (radius x) t) = scalar M b q c (radius x) ∘ Real.cos := rfl
      change -((if i = R₁ then deriv (fun t => scalar M b q c t (Real.cos (polar x)))
        (radius x) else 0) + (if i = P₂ then deriv (fun t => V (radius x) t)
          (polar x) else 0)) = _
      rw [(scalar_r q c hd hr).deriv, he, hz.deriv]
      fin_cases i <;> simp
    · simp [potential, hj, SpaceTime.deriv_const_at]
  funext i j
  exact congrArg₂ (· - ·) (dp i j) (dp j i)

/-- Density of contravariant field components in the regular exterior. -/
theorem density (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < radius x)
    (hs : 0 < Real.sin (polar x)) :
    flux Radial.weight (ginvComp (schwarzschild M)) (field (potential M b q c)) x =
      electric (-(Real.sin (polar x) * radial M b q c (radius x) (Real.cos (polar x))))
        (-meridional M b q (radius x) (Real.cos (polar x))) := by
  have hx : radius x ≠ 0 := by linarith
  have hd := regular_square hm hb hr hs
  have hn := D_ne hd
  have hf : (schwarzschild M).metricFn (radius x) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (by linarith : 0 < radius x)).mpr hr)).ne'
  have diag (F : Tensor) (i j : Idx) :
      raise (ginvComp (schwarzschild M) x) F i j =
        ginvComp (schwarzschild M) x i i * ginvComp (schwarzschild M) x j j * F i j := by
    unfold raise
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · intro k _ hk
      rw [ginvComp_off _ x hk.symm, mul_zero, zero_mul]
    · simp
    · intro k _ hk
      simp [ginvComp_off _ x hk.symm]
    · simp
  have he : (radius x - 2*M) = radius x * (schwarzschild M).metricFn (radius x) := by
    change _ = radius x * (1 - 2*M/radius x)
    field_simp
  have ht : 1 - Real.cos (polar x)^2 = Real.sin (polar x)^2 := by
    linarith [Real.sin_sq_add_cos_sq (polar x)]
  funext i j
  simp only [flux, diag, field_eq q c hx hd]
  fin_cases i <;> fin_cases j <;>
    simp [electric, Radial.weight, abs_of_pos hs, meridional, ht, he] <;> field_simp

private def A (M b q c r θ : ℝ) := -(Real.sin θ * radial M b q c r (Real.cos θ))
private def B (M b q r θ : ℝ) := -meridional M b q r (Real.cos θ)

private theorem differentiable (q c : ℝ)
    (hd : 0 < square M b (radius x) (Real.cos (polar x))) :
    DifferentiableAt ℝ (fun y => A M b q c (radius y) (polar y)) x ∧
    DifferentiableAt ℝ (fun y => B M b q (radius y) (polar y)) x := by
  have hR := SpaceTime.differentiableAt_coord R₁ x
  have hZ := (SpaceTime.differentiableAt_coord P₂ x).cos
  have hS : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => square M b (radius y) (Real.cos (polar y))) x :=
    ((((hR.sub_const M).pow 2).add_const ((b-M)^2)).sub
      ((((hR.sub_const M).const_mul 2).mul_const (b-M)).mul hZ)).sub
      (((hZ.pow 2).const_sub 1).const_mul (M^2))
  have hN : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => N M b (radius y) (Real.cos (polar y))) x :=
    ((hR.sub_const M).mul_const (b-M)).sub (hZ.const_mul (M^2))
  have hD := hS.sqrt hd.ne'
  have hd₁ := hD.inv (by exact D_ne hd)
  have hd₃ := (hD.pow 3).inv (by exact pow_ne_zero 3 (D_ne hd))
  have hk := hN.mul hd₁
  have hv := ((((hR.sub_const M).mul hZ).const_sub (b-M)).const_mul
    (b*(b-2*M))).mul hd₃
  simp only [A, B, meridional, radial, kernel, div_eq_mul_inv]
  exact ⟨((SpaceTime.differentiableAt_coord P₂ x).sin.mul
      (((hk.add_const c).sub (hR.mul hv)).const_mul (q*b⁻¹))).neg,
    (((hR.mul_const (b*(b-2*M))).mul
      (((hZ.pow 2).const_sub 1).mul hd₃)).const_mul (q*b⁻¹)).neg⟩

private theorem polar_deriv (F : ℝ → ℝ → ℝ)
    (hd : DifferentiableAt ℝ (fun z => F (radius z) (polar z)) x) (i : Idx) :
    ∂_ i (fun z => F (radius z) (polar z)) x =
    (if i = R₁ then deriv (fun r => F r (polar x)) (radius x) else 0) +
    (if i = P₂ then deriv (F (radius x)) (polar x) else 0) :=
  SpaceTime.deriv_comp_coord_pair F R₁ P₂ x (by decide) hd i

private theorem static_div (F G : ℝ → ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun z => F (radius z) (polar z)) x)
    (hg : DifferentiableAt ℝ (fun z => G (radius z) (polar z)) x)
    (he : deriv (fun r => F r (polar x)) (radius x) +
      deriv (G (radius x)) (polar x) = 0) (j : Idx) :
    divergence (fun z => electric (F (radius z) (polar z)) (G (radius z) (polar z))) x j = 0 := by
  have four (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f R₁ + f P₂ + f F₃) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]
  rw [divergence, four]
  fin_cases j <;> simp [electric, SpaceTime.deriv_const_at, SpaceTime.deriv_neg_at,
    polar_deriv F hf, polar_deriv G hg, he]

/-- Both vacuum Maxwell laws hold in Physlib's Schwarzschild metric
for every regular exterior point with sin θ > 0, including r = b. -/
theorem maxwell (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < radius x)
    (hs : 0 < Real.sin (polar x)) :
    closed (field (potential M b q c)) x ∧ ∀ j,
      divergence (flux Radial.weight (ginvComp (schwarzschild M))
        (field (potential M b q c))) x j = 0 := by
  have hd := regular_square hm hb hr hs
  refine ⟨homogeneous q c (by linarith) hd, fun j => ?_⟩
  have near : ∀ᶠ z in 𝓝 x, 2*M < radius z ∧ 0 < Real.sin (polar z) :=
    ((SpaceTime.differentiableAt_coord R₁ x).continuousAt.eventually_const_lt hr).and
      ((Real.continuous_sin.continuousAt.comp (SpaceTime.differentiableAt_coord P₂ x).continuousAt).eventually
        (lt_mem_nhds hs))
  have ha : deriv (fun t => A M b q c t (polar x)) (radius x) +
      deriv (B M b q (radius x)) (polar x) = 0 := by
    have he := ((radial_r q c hd).const_mul (Real.sin (polar x))).neg.deriv
    have hf := ((meridional_z q hd).comp (polar x) (Real.hasDerivAt_cos (polar x))).neg.deriv
    have hh := balance q c hd
    rw [(radial_r q c hd).deriv, (meridional_z q hd).deriv] at hh
    unfold A B
    simp only [Pi.neg_def, Function.comp_def] at he hf
    rw [he, hf, hh]
    ring
  obtain ⟨hf, hg⟩ := differentiable q c hd
  refine Eq.trans ?_ (static_div _ _ hf hg ha j)
  exact Finset.sum_congr rfl fun i _ => SpaceTime.deriv_congr_nhds i
    (near.mono fun z hz => congrFun (congrFun (density q c hm hb hz.1 hz.2) i) j)

end PhyslibElectromagnetism.Curved.Copson
