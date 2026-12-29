/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Interference
public import PhyslibElectromagnetism.Optics.Fresnel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Coherence from incident field overlap

Use a complex inner product space of power-normalised fields. For example
two orthogonal polarisations give ℂ², while a time or spatial average
can be modelled by an L² inner product. Squared norms are in watts.
Use the real sum and difference convention after absorbing fixed phases.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Interference
open scoped InnerProductSpace
open Complex
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Equal output amplitudes k for nonzero single-port illumination
and total power conservation force the half-power normalisation. -/
theorem splitting (u : V) (k : ℂ) (hu : u ≠ 0)
    (energy : ‖k • u‖^2 + ‖k • u‖^2 = ‖u‖^2) : ‖k‖^2 = 1/2 := by
  rw [norm_smul, mul_pow] at energy
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  linarith

/-- Normalised mutual coherence. Defined as zero on a dark arm. -/
def contrast (u v : V) := ‖⟪u,v⟫_ℂ‖/(‖u‖*‖v‖)

/-- Cauchy–Schwarz supplies the coherence constraint used by the
scalar power model. It includes orthogonal and dark inputs. -/
theorem contrast_bounds (u v : V) : 0 ≤ contrast u v ∧ contrast u v ≤ 1 := by
  unfold contrast
  refine ⟨by positivity, ?_⟩
  by_cases h : ‖u‖*‖v‖ = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
      (norm_inner_le_norm _ _)

private theorem overlap (u v : V) :
    contrast u v * ‖u‖ * ‖v‖ = ‖⟪u,v⟫_ℂ‖ := by
  by_cases h : u = 0 ∨ v = 0
  · rcases h with h|h <;> simp [h]
  rw [not_or] at h
  rw [mul_assoc]
  exact div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr h.1) (norm_ne_zero_iff.mpr h.2))

/-- Adding a phase delay to the second input rotates the measured
overlap even when the vectors are not collinear. -/
theorem phase_overlap (u v : V) (δ : ℝ) :
    (⟪u, exp (δ*I) • v⟫_ℂ).re =
      contrast u v * ‖u‖ * ‖v‖ * Real.cos (δ + arg ⟪u,v⟫_ℂ) := by
  rw [inner_smul_right, overlap, Complex.mul_re, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, Real.cos_add]
  linarith only [congrArg (fun x => Real.cos δ*x) (norm_mul_cos_arg ⟪u,v⟫_ℂ),
    congrArg (fun x => Real.sin δ*x) (norm_mul_sin_arg ⟪u,v⟫_ℂ)]

/-- Square-law detection of a balanced linear combiner yields both
scalar port formulas for arbitrary coherent mode vectors. No independent
visibility or phase fit is needed. -/
theorem from_fields (u v : V) (k : ℂ) (δ : ℝ) (hk : ‖k‖^2 = 1/2) :
    let φ := δ + arg ⟪u,v⟫_ℂ
    ‖k • (u + exp (δ*I) • v)‖^2 = port ‖u‖ ‖v‖ (contrast u v) φ ∧
    ‖k • (u - exp (δ*I) • v)‖^2 = port ‖u‖ ‖v‖ (contrast u v) (φ+Real.pi) := by
  have h : ‖exp (δ*I) • v‖ = ‖v‖ := by simp [norm_smul, Complex.norm_exp]
  dsimp only
  rw [norm_smul, norm_smul k, mul_pow, mul_pow, hk, norm_add_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ), h]
  have coe (z : ℂ) : RCLike.re z = z.re := rfl
  simp only [coe, port, Real.cos_add_pi]
  constructor <;> linarith only [phase_overlap u v δ]

/-- One concrete Maxwell realisation of the balanced combiner. Set
Y₁/Y₂ = m², m = 1 + √2, and scale first-side electric quadratures
by m so both powers have the same units. Given only tangential E,H
continuity, outgoing quadratures are k(a+b), k(a−b) and k² = 1/2.
Apply separately to real and imaginary parts at a lossless interface. -/
theorem balanced_interface (m a b c d : ℝ) (hm : 0 < m) (hr : m^2 = 2*m+1)
    (he : a/m + c/m = d+b) (hh : m^2*(a/m-c/m) = 1*(d-b)) :
    let k := (m-1)/2
    c = k*(a+b) ∧ d = k*(a-b) ∧ k^2 = 1/2 := by
  obtain ⟨left,right⟩ := (Fresnel.boundary_iff (sq_pos_of_pos hm) one_pos
    (a/m) b (c/m) d).mp ⟨he,hh⟩
  unfold Fresnel.outgoing at left right
  field_simp at left right
  dsimp only
  refine ⟨?_, ?_, by linarith⟩
  · apply mul_left_cancel₀ (show m^2+1 ≠ 0 by positivity)
    linarith only [left, congrArg (fun z => z*a) hr, congrArg (fun z => z*b) hr,
      congrArg (fun z => z*m*a) hr, congrArg (fun z => z*m*b) hr]
  · apply mul_left_cancel₀ (show m^2+1 ≠ 0 by positivity)
    linarith only [right, congrArg (fun z => z*a) hr, congrArg (fun z => z*b) hr,
      congrArg (fun z => z*m*a) hr, congrArg (fun z => z*m*b) hr]

end PhyslibElectromagnetism.Interference
