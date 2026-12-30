/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.FrequencyMatrix
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unitary scattering for continuous frequency spectra

Take the L² space of the two asymptotic amplitudes as a function of
positive real frequency. Use Lebesgue measure for ordinary frequency
packets, or any measure encoding a common weight in both ports. The
continuous dependence proved in FrequencyMatrix is essential for
descent to almost-everywhere equivalence classes.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

open MeasureTheory

/-- Lebesgue measure dω on the open positive frequency axis. -/
abbrev dω := Measure.comap (Subtype.val : Frequency → ℝ) volume

/-- Two-ended finite-power spectra for the chosen frequency measure. -/
abbrev Spectrum (μ : Measure Frequency) := Lp Ports 2 μ

variable {μ : Measure Frequency} {M : ℝ}

/-- Bundle of isometric port maps continuous in frequency and data,
in both directions. -/
structure MatrixFamily where
  matrix : Frequency → Ports ≃ₗᵢ[ℂ] Ports
  forward : Continuous (fun p : Frequency × Ports => matrix p.1 p.2)
  backward : Continuous (fun p : Frequency × Ports => (matrix p.1).symm p.2)

namespace MatrixFamily
variable (P : MatrixFamily)

/-- Reverse the input and output ports pointwise. -/
def inverse : MatrixFamily :=
  ⟨fun w => (P.matrix w).symm, P.backward, P.forward⟩

/-- Pointwise scattering preserves square integrability. -/
theorem mem (a : Spectrum μ) : MemLp (fun w => P.matrix w (a w)) 2 μ := by
  apply (Lp.memLp a).congr_norm
  · exact P.forward.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp a).aestronglyMeasurable)
  · exact Eventually.of_forall fun w => ((P.matrix w).norm_map _).symm

/-- Pointwise multiplication, as an element of the same L² space. -/
def act (a : Spectrum μ) : Spectrum μ := (P.mem a).toLp _

/-- The fibre formula holds almost everywhere. -/
theorem formula (a : Spectrum μ) : ∀ᵐ w ∂μ, P.act a w = P.matrix w (a w) :=
  (P.mem a).coeFn_toLp

/-- The direct integral of the isometric port maps, with explicit
inverse. This proves surjectivity on the entire spectrum space. -/
def operator (μ : Measure Frequency) : Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ where
  toFun := P.act
  invFun := P.inverse.act
  left_inv a := by
    apply Lp.ext
    filter_upwards [P.inverse.formula (P.act a),P.formula a] with w hw ha
    rw [hw,ha]
    exact (P.matrix w).symm_apply_apply _
  right_inv a := by
    apply Lp.ext
    filter_upwards [P.formula (P.inverse.act a),P.inverse.formula a] with w hw ha
    rw [hw,ha]
    exact (P.matrix w).apply_symm_apply _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [P.formula (a+b),P.formula a,P.formula b,Lp.coeFn_add a b,
      Lp.coeFn_add (P.act a) (P.act b)] with w hw ha hb hi ho
    simp only [hw,hi,ho,Pi.add_apply,map_add,ha,hb]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [P.formula (c • a),P.formula a,Lp.coeFn_smul c a,Lp.coeFn_smul c (P.act a)]
      with w hw ha hi ho
    change P.act (c • a) w = (c • P.act a) w
    simp only [hw,hi,ho,Pi.smul_apply,map_smul,ha]
  norm_map' a := by
    change ‖P.act a‖ = ‖a‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
    filter_upwards [P.formula a] with w hw
    rw [hw,LinearIsometryEquiv.norm_map]

end MatrixFamily

variable (l : ℕ) (hM : 0 < M)

/-- The Schwarzschild family, obtained from the compact radial flow. -/
def physicalFamily : MatrixFamily :=
  ⟨fibre l hM,fibre_continuous l hM,inverse_continuous l hM⟩

/-- Continuous-frequency Schwarzschild scattering at fixed degree.
Both parities and every azimuthal order use the same radial transfer. -/
def spectralScattering (μ : Measure Frequency) : Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ :=
  (physicalFamily l hM).operator μ

/-- The unitary operator has the unique radial input-output law
almost everywhere in frequency. -/
theorem spectral_formula (a : Spectrum μ) :
    ∀ᵐ w ∂μ, spectralScattering l hM μ a w = fibre l hM w (a w) :=
  (physicalFamily l hM).formula a

/-- Preservation of complex interference over the entire frequency
axis in ordinary Lebesgue spectral power. -/
theorem spectral_interference (a b : Spectrum dω) :
    inner ℂ (spectralScattering l hM dω a) (spectralScattering l hM dω b) = inner ℂ a b :=
  (spectralScattering l hM dω).inner_map_map a b

/-- Identification of the unitary law by actual scattering traces
of arbitrary radial solutions. -/
theorem spectral_iff (a b : Spectrum μ) :
    b = spectralScattering l hM μ a ↔
    ∀ᵐ w : Frequency ∂μ, ∃ m n, Harmonic l M w m n (a w 0) (a w 1) (b w 1) (b w 0) := by
  constructor
  · rintro rfl
    filter_upwards [spectral_formula l hM a] with w hw
    rw [hw]
    obtain ⟨p,q,h⟩ := (frequencyFrame l hM w).construct hM w.property (a w 0) (a w 1)
    refine ⟨_,_,h, fun t => ?_,fun t => ?_⟩
    · change Real.cos (w.val*t+0) = _
      rw [add_zero]
    · change Real.cos (w.val*t + -Real.pi/2) = _
      rw [neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  · intro h
    apply Lp.ext
    filter_upwards [h,spectral_formula l hM a] with w hw he
    obtain ⟨m,n,t⟩ := hw
    have r := t.state
    have e := ((frequencyFrame l hM w).ports_iff_outputs hM r.re r.im r.horizon).mp r.infinity
    rw [he]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact e.2
    · exact e.1

end PhyslibElectromagnetism.Curved.SphericalWave
