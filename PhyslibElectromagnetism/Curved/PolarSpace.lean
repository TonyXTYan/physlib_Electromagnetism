/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.LegendreSpan
public import PhyslibElectromagnetism.Curved.LegendreOrthogonal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Polar Hilbert space and normalised harmonics

The polar measure is Lebesgue dx on [−1,1]. It has full support
and gives no mass to the two poles. The normalisation comes from the
actual L² norm of the nonzero associated Legendre function.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

open MeasureTheory
open scoped ComplexConjugate

/-- The polar part of spherical area measure, with mass two. -/
abbrev latMeasure := Measure.comap (Subtype.val : Latitude → ℝ) volume

private theorem image_measure (s : Set Latitude) :
    latMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply _ _

/-- The closed polar interval has finite measure. -/
instance finite_latMeasure : IsFiniteMeasure latMeasure where
  measure_univ_lt_top := by
    rw [image_measure,image_univ,Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top

/-- The open sets in the polar interval have positive measure whenever
nonempty, including neighbourhoods of the poles. -/
instance positive_latMeasure : latMeasure.IsOpenPosMeasure where
  open_pos U ho hn := by
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
    obtain ⟨x,hx⟩ := hn
    have hc : x.val ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact x.property
    have h := (hV.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp hc V hV hx)
    rw [image_measure,image_preimage_eq_inter_range,Subtype.range_coe]
    exact (h.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'

/-- The poles are null, so the angular weight is invertible almost everywhere. -/
theorem weight_ae (k : ℕ) :
    ∀ᵐ x : Latitude ∂latMeasure, (-Real.sqrt (1-x.val^2))^k ≠ 0 := by
  rw [ae_iff,image_measure]
  have he : volume ({-1,1} : Set ℝ) = 0 := (Set.finite_singleton _).insert _ |>.measure_zero _
  refine measure_mono_null ?_ he
  rintro _ ⟨x,hx,rfl⟩
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  have a := lt_of_le_of_ne x.property.1 (Ne.symm h.1)
  have b := lt_of_le_of_ne x.property.2 h.2
  have hp : 0 < 1-x.val^2 := by nlinarith
  exact hx (pow_ne_zero _ (neg_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'))

/-- Complex polar data in area measure. -/
abbrev Polar := Lp ℂ 2 latMeasure

/-- The continuous representative on the closed interval. -/
def angularPart (l k : ℕ) : C(Latitude, ℂ) :=
  ⟨fun x => polarMode l k x,
    Complex.continuous_ofReal.comp ((polarMode_continuous l k).comp continuous_subtype_val)⟩

/-- The index n starts at the lowest physical degree ℓ = k. -/
def raw (k n : ℕ) : Polar :=
  ContinuousMap.toLp 2 latMeasure ℂ (angularPart (k+n) k)

/-- Equality almost everywhere with the explicit functions. -/
theorem raw_ae (k n : ℕ) :
    ⇑(raw k n) =ᵐ[latMeasure] fun x => (polarMode (k+n) k x : ℂ) :=
  ContinuousMap.coeFn_toLp latMeasure (angularPart (k+n) k)

/-- Nonzero polar vector at every allowed order and degree. -/
theorem raw_ne (k n : ℕ) : raw k n ≠ 0 := by
  intro h
  obtain ⟨θ,hθ,hp⟩ := assoc_nonzero (k+n) k (Nat.le_add_right _ _)
  have e : angularPart (k+n) k = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) latMeasure
    rwa [map_zero]
  have a := congrArg (fun f : C(Latitude, ℂ) => f ⟨cos θ, cos_mem_Icc θ⟩) e
  change (polarMode (k+n) k (cos θ) : ℂ) = 0 at a
  rw [polarMode_cos _ _ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2),Complex.ofReal_eq_zero] at a
  exact hp a

/-- The weighted Wronskian identity implies orthogonality in this
complex Hilbert space. -/
theorem raw_orthogonal (k : ℕ) {n m : ℕ} (h : n ≠ m) :
    inner ℂ (raw k n) (raw k m) = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ x : Latitude, ((polarMode (k+n) k x * polarMode (k+m) k x : ℝ) : ℂ) ∂latMeasure := by
      apply integral_congr_ae
      filter_upwards [raw_ae k n,raw_ae k m] with x hx hy
      simp only [RCLike.inner_apply',hx,hy,Complex.conj_ofReal,Complex.ofReal_mul]
    _ = 0 := by
      rw [integral_complex_ofReal, integral_subtype_comap measurableSet_Icc
        (fun x => polarMode (k+n) k x * polarMode (k+m) k x),
        polarMode_orthogonal k (by omega : k+n ≠ k+m), Complex.ofReal_zero]

/-- Unit polar eigenfunction with fixed Condon–Shortley phase. -/
def unitPolar (k n : ℕ) : Polar := (‖raw k n‖ : ℂ)⁻¹ • raw k n

/-- The normalised polar eigenfunctions form an orthonormal system. -/
theorem unitPolar_orthonormal (k : ℕ) : Orthonormal ℂ (unitPolar k) := by
  constructor
  · intro n
    rw [unitPolar,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne k n))]
  · intro n m h
    rw [unitPolar,unitPolar,inner_smul_left,inner_smul_right,raw_orthogonal k h,mul_zero,mul_zero]

end PhyslibElectromagnetism.Curved.Angular
