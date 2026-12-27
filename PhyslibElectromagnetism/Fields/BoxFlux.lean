/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibAlpha.Electromagnetism.BoxChargeConservation
public import Mathlib.Tactic.Ring

/-!
# Gauss flux through six coordinate faces

Use a right-handed inertial frame at a single time in free space. The
coordinates aᵢ ≤ bᵢ are in metres. Physlib's fields live on `Space 3`.
Integrate their components in Cartesian coordinates with Lebesgue area or
volume, as in `Space.integral_div_box`. Coincident opposite faces cancel.

The electric law uses a smooth potential and four-current satisfying
Physlib's sourced action equation. The magnetic law needs only a C²
potential. Neither statement covers jumps, point sources, singularities on
the boundary or arbitrary curved surfaces.

The affine examples evaluate the face integrals directly, independently of
Maxwell's equations. A uniform offset can change the readings on individual
faces but never their net outward flux.
-/

@[expose] public section

namespace PhyslibElectromagnetism.BoxFlux

open MeasureTheory Set Space
local notation "Vec" => EuclideanSpace ℝ (Fin 3)

/-- Flux of F through a cross-section xᵢ = s, counted towards increasing xᵢ.
The two exterior faces correspond to s = aᵢ and s = bᵢ. -/
noncomputable def face (F : Space 3 → Vec) (a b : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F ⟨i.insertNth s y⟩ i

/-- Net outward flux, summing the upper face minus the lower face on each axis. -/
noncomputable def outward (F : Space 3 → Vec) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i, (face F a b i (b i) - face F a b i (a i))

/-- The Cartesian divergence theorem for a C¹ field on an ordered box. -/
theorem outward_eq_integral_div (F : Space 3 → Vec) (hF : ContDiff ℝ 1 F)
    (a b : Fin 3 → ℝ) (hab : a ≤ b) :
    outward F a b = ∫ x in Icc a b, (∇ ⬝ F) ⟨x⟩ :=
  (Space.integral_div_box (n := 2) F hF a b hab).symm

open Electromagnetism

/-- The fixed-time electric integral law only needs a C¹ field and the
electric divergence equation on the box. The integral is over coordinates.
The permittivity in `FreeSpace` is strictly positive. -/
theorem gauss_electric_of_div (𝓕 : FreeSpace) (E : Space 3 → Vec) (ρ : Space 3 → ℝ)
    (a b : Fin 3 → ℝ) (hab : a ≤ b) (hE : ContDiff ℝ 1 E)
    (hρ : ∀ x ∈ Icc a b, (∇ ⬝ E) ⟨x⟩ = ρ ⟨x⟩ / 𝓕.ε₀) :
    outward E a b = (∫ x in Icc a b, ρ ⟨x⟩) / 𝓕.ε₀ := by
  rw [outward_eq_integral_div _ hE a b hab, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Icc hρ

section Maxwell

open ElectromagneticPotential ContDiff

/-- At fixed time t the outward flux of E (V m) through an ordered box equals
the enclosed charge (C) divided by ε₀ (F/m). Assume smooth V and J and the
sourced Maxwell equation in the form `IsExtrema`. The density is in C/m³. -/
theorem gauss_electric (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) (t : Time) (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) :
    outward (V.electricField 𝓕.c t) a b =
      (∫ x in Icc a b, J.chargeDensity 𝓕.c t ⟨x⟩) / 𝓕.ε₀ := by
  have hE : ContDiff ℝ 1 (V.electricField 𝓕.c t) :=
    (electricField_contDiff (n := 1) (c := 𝓕.c)
      (hV.of_le (WithTop.coe_le_coe.mpr le_top))).comp (f := fun x => (t, x)) (by fun_prop)
  exact gauss_electric_of_div 𝓕 _ _ a b hab hE
    (fun x _ => ThreeDimension.gaussLawElectric V J t ⟨x⟩ h hV hJ)

/-- At fixed time t the outward flux of B (T m² or Wb) through an ordered
box is zero for every C² potential, with no hypothesis on the current.
Use the C² form of Physlib's magnetic Gauss law. -/
theorem gauss_magnetic (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (t : Time) (a b : Fin 3 → ℝ) (hab : a ≤ b) (hV : ContDiff ℝ 2 V) :
    outward (V.magneticField 𝓕.c t) a b = 0 := by
  have hA : ContDiff ℝ 2 (V.vectorPotential 𝓕.c t) :=
    (V.vectorPotential_contDiff (c := 𝓕.c) hV).comp (f := fun x => (t, x)) (by fun_prop)
  have hB : ContDiff ℝ 1 (V.magneticField 𝓕.c t) :=
    Space.curl_contDiff (n := 1) _ hA
  rw [outward_eq_integral_div _ hB a b hab, V.magneticField_div_eq_zero hV t]
  simp

end Maxwell

/-- A uniform field contributes equal positive-axis fluxes on opposite faces. -/
theorem uniform_pair (v : Vec) (a b : Fin 3 → ℝ) (i : Fin 3) :
    face (fun _ => v) a b i (b i) = face (fun _ => v) a b i (a i) := rfl

/-- A uniform field has zero outward flux, even when its face integrals are nonzero. -/
theorem uniform_outward (v : Vec) (a b : Fin 3 → ℝ) :
    outward (fun _ => v) a b = 0 := by
  simp only [outward, uniform_pair, sub_self, Finset.sum_const_zero]

/-- In Cartesian coordinates Fᵢ(x) = vᵢ + k xᵢ. For an electric field v is in
V/m and the common gradient k is in V/m². -/
noncomputable def affine (v : Vec) (k : ℝ) (x : Space 3) : Vec :=
  v + k • Space.basis.repr x

/-- The affine example has constant divergence 3k. -/
theorem affine_div (v : Vec) (k : ℝ) (x : Space 3) : (∇ ⬝ affine v k) x = 3 * k := by
  have partial_eq (i : Fin 3) : ∂[i] (fun y => affine v k y i) x = k := by
    simp only [Space.deriv_eq_fderiv_basis, affine, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Space.basis_repr_apply, fderiv_const_add]
    rw [fderiv_const_mul (by fun_prop)]
    simp [Space.fderiv_eval_apply]
  simp only [Space.div, partial_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Direct integration of an affine field on one face of an ordered box
gives its constant normal component times the transverse area. -/
theorem affine_face (v : Vec) (k : ℝ) (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (i : Fin 3) (s : ℝ) :
    face (affine v k) a b i s =
      (∏ j, (b (i.succAbove j) - a (i.succAbove j))) * (v i + k * s) := by
  have hle : a ∘ i.succAbove ≤ b ∘ i.succAbove := fun j => hab _
  simp only [face, affine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Space.basis_repr_apply, Fin.insertNth_apply_same, setIntegral_const,
    Measure.real, Real.volume_Icc_pi_toReal hle, Function.comp_apply]

/-- Each opposing pair of an ordered box contributes k times the volume.
The common offset v cancels exactly. -/
theorem affine_pair (v : Vec) (k : ℝ) (a b : Fin 3 → ℝ) (hab : a ≤ b) (i : Fin 3) :
    face (affine v k) a b i (b i) - face (affine v k) a b i (a i) =
      k * ∏ j, (b j - a j) := by
  rw [affine_face v k a b hab, affine_face v k a b hab,
      Fin.prod_univ_succAbove (fun j => b j - a j) i]
  ring

/-- Summing all six faces gives 3k times the volume of the ordered box. -/
theorem affine_outward (v : Vec) (k : ℝ) (a b : Fin 3 → ℝ) (hab : a ≤ b) :
    outward (affine v k) a b = 3 * k * ∏ j, (b j - a j) := by
  simp only [outward, affine_pair v k a b hab, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The affine example realises a uniform density 3kε₀ on every ordered
box. This checks the electric Gauss constraint without prescribing the
remaining Maxwell data or imposing decay at infinity. -/
theorem affine_gauss (𝓕 : FreeSpace) (v : Vec) (k : ℝ)
    (a b : Fin 3 → ℝ) (hab : a ≤ b) :
    outward (affine v k) a b = (∫ _ in Icc a b, 3 * k * 𝓕.ε₀) / 𝓕.ε₀ := by
  apply gauss_electric_of_div 𝓕 _ (fun _ => 3 * k * 𝓕.ε₀) a b hab
  · exact contDiff_const.add (Space.basis.repr.contDiff.const_smul k)
  · intro x _
    rw [affine_div, mul_div_cancel_right₀ _ 𝓕.ε₀_ne_zero]

end PhyslibElectromagnetism.BoxFlux
