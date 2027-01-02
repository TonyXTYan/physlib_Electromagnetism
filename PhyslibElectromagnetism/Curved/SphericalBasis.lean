/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.PolarBasis
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Completeness and Parseval on the sphere

Use the iterated Hilbert space L²(dx; L²(dφ/(2π))) with x = cos θ.
Thus the area measure is divided by 2π. Index by the signed azimuthal
number m and n ≥ 0, so ℓ = |m| + n. The monopole is present in this
scalar basis. The radiative Maxwell sectors omit that one coefficient.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

open MeasureTheory

/-- The azimuthal period is 2π radians. -/
instance azimuthPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Complex functions of azimuth in normalised Haar measure. -/
abbrev Azimuth := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

/-- Scalar angular data in iterated spherical area measure. -/
abbrev SphereData := Lp Azimuth 2 latMeasure

/-- The azimuthal Fourier coefficient as a polar function. -/
def sector (m : ℤ) (f : SphereData) : Polar :=
  (innerSL ℂ (fourierBasis (T := 2 * Real.pi) m)).compLp f

/-- L² outer product of a polar function with an azimuthal exponential. -/
def tensorMode (m : ℤ) (g : Polar) : SphereData :=
  (ContinuousLinearMap.toSpanSingleton ℂ (fourierBasis (T := 2 * Real.pi) m)).compLp g

/-- The normalised complex scalar spherical harmonics with degree
|m| + n and order m. The polar phase is (−sin θ)^|m|. -/
def harmonic (p : ℤ × ℕ) := tensorMode p.1 (unitPolar p.1.natAbs p.2)

/-- The abstract sector function is given by the actual Fourier
integral for almost every latitude. -/
theorem sector_ae (m : ℤ) (f : SphereData) :
    ∀ᵐ x ∂latMeasure, sector m f x = fourierCoeff (f x) m := by
  filter_upwards [(innerSL ℂ (fourierBasis (T := 2 * Real.pi) m)).coeFn_compLp f] with x hx
  rw [sector, hx, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  rfl

/-- Real and imaginary parts of the azimuthal exponential for k ≥ 0
are the two real phases used by the Maxwell scattering fields. -/
theorem fourier_phase (k : ℕ) (φ : ℝ) :
    let z := fourier (k : ℤ) (φ : AddCircle (2 * Real.pi))
    z.re = phase k 0 φ ∧ z.im = phase k (-Real.pi/2) φ := by
  have e : fourier (k : ℤ) (φ : AddCircle (2 * Real.pi)) =
      Complex.exp (((k : ℝ)*φ : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  simp only [e,Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,phase,add_zero,
    neg_div, ← sub_eq_add_neg,Real.cos_sub_pi_div_two, and_self]

/-- Spherical analysis is azimuthal Fourier analysis followed by the
polar inner product in the corresponding sector. -/
theorem tensor_inner (m : ℤ) (g : Polar) (f : SphereData) :
    inner ℂ (tensorMode m g) f = inner ℂ g (sector m f) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  let e := fourierBasis (T := 2 * Real.pi) m
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ e).coeFn_compLp g,
    (innerSL ℂ e).coeFn_compLp f] with x hx hy
  dsimp only [e] at hx hy
  simp only [tensorMode,sector,hx,hy,ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply,inner_smul_left,RCLike.inner_apply']

private theorem sector_tensor (i j : ℤ) (f : Polar) :
    sector i (tensorMode j f) = if i = j then f else 0 := by
  let e := fourierBasis (T := 2 * Real.pi)
  have he := (orthonormal_iff_ite.mp e.orthonormal) i j
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (e j)).coeFn_compLp f,
    (innerSL ℂ (e i)).coeFn_compLp (tensorMode j f), Lp.coeFn_zero ℂ 2 latMeasure]
    with x hx hy hz
  rw [sector,hy,tensorMode,hx,ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply,inner_smul_right,he]
  split_ifs
  · exact mul_one _
  · rw [mul_zero]
    exact hz.symm

/-- Joint orthonormality in signed azimuth and degree. -/
theorem harmonic_orthonormal : Orthonormal ℂ harmonic := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,n⟩ ⟨j,m⟩
  simp only [harmonic,tensor_inner,sector_tensor, Prod.mk.injEq]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,true_and]
    exact (orthonormal_iff_ite.mp (unitPolar_orthonormal _)) n m
  · simp [h]

private theorem basis_zero {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) {f : E} (h : ∀ i, inner ℂ (b i) f = 0) : f = 0 := by
  apply b.repr.injective
  rw [map_zero]
  apply lp.ext
  funext i
  exact (b.repr_apply_apply f i).trans (h i)

/-- Joint completeness. The argument first recovers each polar
coefficient as an L² vector, then uses countability to recover all
azimuthal coefficients at almost every latitude simultaneously. -/
theorem harmonic_total (f : SphereData) (h : ∀ p, inner ℂ (harmonic p) f = 0) : f = 0 := by
  have hs (m : ℤ) : sector m f = 0 := by
    apply basis_zero (polarBasis m.natAbs)
    intro n
    rw [polarBasis_apply, ← tensor_inner]
    exact h (m,n)
  have he : ∀ᵐ x ∂latMeasure, ∀ i, fourierCoeff (f x) i = 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [sector_ae i f, Lp.coeFn_zero ℂ 2 latMeasure] with x hx hz
    rw [← hx, hs, hz]
    rfl
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_zero Azimuth 2 latMeasure] with x hx hz
  rw [hz]
  apply basis_zero fourierBasis
  intro i
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  exact hx i

/-- Triviality of the spherical orthogonal complement. -/
theorem harmonic_complete : (Submodule.span ℂ (range harmonic))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  exact harmonic_total f (fun p => (Submodule.mem_orthogonal _ _).mp hf _
    (Submodule.subset_span (mem_range_self p)))

/-- Unitary spherical Fourier transform on the entire scalar space. -/
def sphereBasis : HilbertBasis (ℤ × ℕ) ℂ SphereData :=
  HilbertBasis.mkOfOrthogonalEqBot harmonic_orthonormal harmonic_complete

/-- L² reconstruction in the explicitly separated spherical modes. -/
theorem sphere_reconstruction (f : SphereData) :
    HasSum (fun p => inner ℂ (harmonic p) f • harmonic p) f := by
  simpa only [HilbertBasis.repr_apply_apply, sphereBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
    using sphereBasis.hasSum_repr f

/-- Parseval with the squared area norm and all signed orders. -/
theorem sphere_parseval (f : SphereData) :
    HasSum (fun p => ‖inner ℂ (harmonic p) f‖^2) (‖f‖^2) := by
  have h := lp.hasSum_norm (by norm_num) (sphereBasis.repr f)
  simpa [HilbertBasis.repr_apply_apply,sphereBasis,HilbertBasis.coe_mkOfOrthogonalEqBot] using h

end PhyslibElectromagnetism.Curved.Angular
