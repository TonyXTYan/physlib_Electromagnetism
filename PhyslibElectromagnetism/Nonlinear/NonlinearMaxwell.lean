/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Instantaneous scalar Kerr and saturating dielectric response

In a stationary, local dielectric let E be the real transverse electric
field in V/m and d = D/ε₀ the scaled electric displacement in V/m. The
linear relative permittivity is ε > 0. The scalar cubic coefficient χ
and saturation parameter β have units m²/V² and are nonnegative. β = 0
recovers the cubic law. No carrier averaging, dispersion or loss is used.

The energy density divided by ε₀ is E d minus the electric coenergy.
Its derivative supplies the power density E ∂ₜD after restoring ε₀.
All constitutive identities are pointwise, away from material interfaces.
-/

@[expose] public section

noncomputable section
namespace PhyslibElectromagnetism.NonlinearMaxwell

/-- Electric displacement divided by the vacuum permittivity. -/
def displacement (ε χ β E : ℝ) : ℝ := ε*E + χ*E^3/(1 + β*E^2)

/-- Incremental relative permittivity for small perturbations around E. -/
def slope (ε χ β E : ℝ) : ℝ := ε + χ*E^2*(3 + β*E^2)/(1 + β*E^2)^2

/-- The scalar law has the stated differential response on the whole real
axis when the saturation parameter is nonnegative. -/
theorem displacement_deriv (ε χ β E : ℝ) (hβ : 0 ≤ β) :
    HasDerivAt (displacement ε χ β) (slope ε χ β E) E := by
  have h := hasDerivAt_id' E
  have hn : 0 < 1 + β*E^2 := by positivity
  refine ((h.const_mul ε).add (((h.pow 3).const_mul χ).div
    (((h.pow 2).const_mul β).const_add 1) hn.ne')).congr_deriv ?_
  simp only [slope, Pi.pow_apply]
  field_simp
  ring

/-- Nonnegative cubic and saturation coefficients bound the differential
permittivity below by the linear relative permittivity. -/
theorem slope_lower (ε χ β E : ℝ) (hχ : 0 ≤ χ) (hβ : 0 ≤ β) :
    ε ≤ slope ε χ β E := by
  unfold slope
  exact le_add_of_nonneg_right (by positivity)

/-- For ε > 0, χ ≥ 0 and β ≥ 0 no two fields give the same displacement. -/
theorem strict_increase (ε χ β : ℝ) (hε : 0 < ε) (hχ : 0 ≤ χ) (hβ : 0 ≤ β) :
    StrictMono (displacement ε χ β) := by
  apply strictMono_of_deriv_pos
  intro E
  rw [(displacement_deriv ε χ β E hβ).deriv]
  exact lt_of_lt_of_le hε (slope_lower ε χ β E hχ hβ)

/-- Every scaled displacement has one real field, bracketed by the
linear estimates ±|d|/ε. This includes zero displacement. -/
theorem inverse_exists (ε χ β d : ℝ) (hε : 0 < ε) (hχ : 0 ≤ χ) (hβ : 0 ≤ β) :
    ∃! E : ℝ, |E| ≤ |d|/ε ∧ displacement ε χ β E = d := by
  let L := |d|/ε
  have hl : 0 ≤ L := div_nonneg (abs_nonneg d) hε.le
  have bound : |d| ≤ displacement ε χ β L := by
    calc
      _ = ε*L := by unfold L; field_simp
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have lower : displacement ε χ β (-L) ≤ d := by
    have h : displacement ε χ β (-L) = -displacement ε χ β L := by
      unfold displacement
      ring
    rw [h]
    exact (neg_le_neg bound).trans (neg_abs_le d)
  have cont : Continuous (displacement ε χ β) :=
    continuous_iff_continuousAt.mpr (fun x => (displacement_deriv ε χ β x hβ).continuousAt)
  obtain ⟨E, hi, he⟩ := intermediate_value_Icc (neg_le_self hl) cont.continuousOn
    (show d ∈ Set.Icc _ _ from ⟨lower, (le_abs_self d).trans bound⟩)
  refine ⟨E, ⟨abs_le.mpr hi, he⟩, ?_⟩
  exact fun x hx => (strict_increase ε χ β hε hχ hβ).injective (hx.2.trans he.symm)

/-- Coenergy per ε₀, the primitive of d that vanishes at E = 0. -/
def coenergy (ε χ β E : ℝ) : ℝ :=
  ε*E^2/2 + if β = 0 then χ*E^4/4
    else χ*(β*E^2 - Real.log (1 + β*E^2))/(2*β^2)

/-- The logarithmic primitive and its cubic-law branch give the same
constitutive derivative as direct integration of d. -/
theorem coenergy_deriv (ε χ β E : ℝ) (hβ : 0 ≤ β) :
    HasDerivAt (coenergy ε χ β) (displacement ε χ β E) E := by
  have h := hasDerivAt_id' E
  have lin := ((h.pow 2).const_mul ε).div_const 2
  by_cases hb : β = 0
  · subst β
    unfold coenergy
    simp only [↓reduceIte]
    refine (lin.add (((h.pow 4).const_mul χ).div_const 4)).congr_deriv ?_
    unfold displacement
    ring
  · have hn : 0 < 1 + β*E^2 := by positivity
    have hq := (h.pow 2).const_mul β
    have hl := (hq.const_add 1).log hn.ne'
    unfold coenergy
    simp only [hb, ↓reduceIte]
    refine (lin.add (((hq.sub hl).const_mul χ).div_const (2*β^2))).congr_deriv ?_
    simp only [displacement, Pi.pow_apply]
    field_simp
    ring

/-- Electric energy density per ε₀. -/
def storage (ε χ β E : ℝ) := E * displacement ε χ β E - coenergy ε χ β E

/-- For a differentiable electric field at fixed position and constant
material parameters, stored power equals E times the displacement rate. -/
theorem storage_rate (ε χ β : ℝ) (hβ : 0 ≤ β) (E : ℝ → ℝ) (t v : ℝ)
    (he : HasDerivAt E v t) :
    HasDerivAt (fun s => storage ε χ β (E s)) (E t * (slope ε χ β (E t)*v)) t := by
  have hd := (displacement_deriv ε χ β (E t) hβ).comp t he
  have hc := (coenergy_deriv ε χ β (E t) hβ).comp t he
  refine ((he.mul hd).sub hc).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- For the pure Kerr law the quartic term in field energy has coefficient
3χ/4. The linear approximation E d / 2 would miss part of this term. -/
theorem kerr_storage (ε χ E : ℝ) :
    storage ε χ 0 E = ε*E^2/2 + 3*χ*E^4/4 := by
  simp only [storage, displacement, coenergy, ↓reduceIte]
  ring

/-- The scaled displacement residual controls the field error in V/m.
For any trial field x and exact field y with d(y) = target, divide the
right-hand side by ε to bound |x − y|. All quantities are real. -/
theorem residual_bound (ε χ β x y target : ℝ)
    (hε : 0 < ε) (hχ : 0 ≤ χ) (hβ : 0 ≤ β) (hy : displacement ε χ β y = target) :
    |x-y| ≤ |displacement ε χ β x - target| / ε := by
  let d := displacement ε χ β
  have diff : Differentiable ℝ d := fun t =>
    (displacement_deriv ε χ β t hβ).differentiableAt
  have lower (t : ℝ) : ε ≤ deriv d t := by
    rw [show deriv d t = slope ε χ β t from (displacement_deriv ε χ β t hβ).deriv]
    exact slope_lower ε χ β t hχ hβ
  rw [le_div_iff₀ hε, mul_comm, ← hy]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_sub_le_image_sub_of_le_deriv diff lower h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (displacement ε χ β x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_sub_le_image_sub_of_le_deriv diff lower h).trans (le_abs_self _)

/-- In a homogeneous region let Eₓ and Hᵧ be measured along a time
slice in seconds, with spatial derivatives Ez, Hz along +z at the same
event. For positive ε₀ and μ, the two curl equations with impressed
current density Jₓ in A/m² give the local energy balance in W/m³.
The electric energy uses E dD and the normal Poynting flux is Eₓ Hᵧ. -/
theorem poynting (ε₀ μ ε χ β Ez Hz J t v w : ℝ) (E H : ℝ → ℝ)
    (hβ : 0 ≤ β) (he : HasDerivAt E v t) (hh : HasDerivAt H w t)
    (ha : ε₀ * (slope ε χ β (E t) * v) = -Hz - J) (hf : μ * w = -Ez) :
    HasDerivAt (fun s => ε₀ * storage ε χ β (E s) + μ * H s ^ 2 / 2)
      (-(Ez * H t + E t * Hz) - E t * J) t := by
  have e := (storage_rate ε χ β hβ E t v he).const_mul ε₀
  have b := ((hh.pow 2).const_mul μ).div_const 2
  refine (e.add b).congr_deriv ?_
  linear_combination E t * ha + H t * hf

end PhyslibElectromagnetism.NonlinearMaxwell
