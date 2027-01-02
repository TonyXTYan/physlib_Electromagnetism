/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FrequencySpace
public import PhyslibElectromagnetism.Curved.SphericalBasis

/-!
# Simultaneous angular and frequency scattering

Use the indices of Angular.sphereBasis, omit the monopole and
double for the two parities. At fixed degree and |m| the radial
operator is scalar in the angular variables. Thus the same law
works for the real sine and cosine pair as for the complex pair.
We realise the real angular pair as Maxwell fields.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

open MeasureTheory GeneralRelativity.Metrics.Spherical SpaceTime

/-- One signed azimuthal order, degree offset and parity. -/
abbrev RadiationIndex := {p : ℤ × ℕ // 0 < p.1.natAbs + p.2} × Bool

/-- Angular degree after excluding the scalar monopole. -/
def degree (c : RadiationIndex) := c.1.val.1.natAbs + c.1.val.2

/-- The physical real angular channel at a fixed frequency. -/
def channelAt (c : RadiationIndex) (w : Frequency) : Channel where
  degree := degree c
  order := c.1.val.1.natAbs
  sine := decide (c.1.val.1 < 0)
  electric := c.2
  frequency := w
  degree_pos := c.1.property
  allowed := Nat.le_add_right _ _
  phase_ok e := Int.natAbs_pos.mpr (ne_of_lt (of_decide_eq_true e))
  positive := w.property

/-- The full two-ended radiative Hilbert space of channel spectra. -/
abbrev Radiation (μ : Measure Frequency) := lp (fun _ : RadiationIndex => Spectrum μ) 2

variable {μ : Measure Frequency} {M : ℝ}

/-- Pointwise action of the fibrewise spectral isometries. -/
def direct (U : RadiationIndex → Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ)
    (a : Radiation μ) : Radiation μ :=
  ⟨fun i => U i (a i), Memℓp.of_norm (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp a).norm)⟩

/-- All angular channels of both polarisations at once, with an
arbitrary positive-frequency spectral measure. -/
def fullScattering (hM : 0 < M) (μ : Measure Frequency) :
    Radiation μ ≃ₗᵢ[ℂ] Radiation μ where
  toFun := direct fun i => spectralScattering (degree i) hM μ
  invFun := direct fun i => (spectralScattering (degree i) hM μ).symm
  left_inv a := by
    apply lp.ext
    exact funext fun i => (spectralScattering (degree i) hM μ).symm_apply_apply (a i)
  right_inv a := by
    apply lp.ext
    exact funext fun i => (spectralScattering (degree i) hM μ).apply_symm_apply (a i)
  map_add' a b := by
    apply lp.ext
    exact funext fun i => map_add (spectralScattering (degree i) hM μ) (a i) (b i)
  map_smul' z a := by
    apply lp.ext
    exact funext fun i => map_smul (spectralScattering (degree i) hM μ) z (a i)
  norm_map' a := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) a]
    simp [direct]

/-- The entire graph of the continuous-frequency operator is
characterised by radial solutions and their vacuum Maxwell fields.
A common exceptional set in frequency suffices for every channel. -/
theorem fullScattering_iff (hM : 0 < M) (a b : Radiation μ) :
    b = fullScattering hM μ a ↔
      ∀ᵐ w : Frequency ∂μ, ∀ i, ∃ m n, Harmonic (degree i) M w m n
        (a i w 0) (a i w 1) (b i w 1) (b i w 0) ∧
        ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
          Vacuum (schwarzschild M) ((channelAt i w).field M m n) x := by
  rw [ae_all_iff]
  constructor
  · rintro rfl i
    filter_upwards [(spectral_iff (degree i) hM (a i) (fullScattering hM μ a i)).mp rfl]
      with w hw
    obtain ⟨m,n,h⟩ := hw
    refine ⟨m,n,h,?_⟩
    intro x hr hs
    have f := h.fields hM (channelAt i w).order (channelAt i w).phase hr hs
    unfold Channel.field
    split_ifs
    · exact f.2
    · exact f.1
  · intro h
    apply lp.ext
    funext i
    apply (spectral_iff (degree i) hM (a i) (b i)).mpr
    filter_upwards [h i] with w hw
    obtain ⟨m,n,d,_⟩ := hw
    exact ⟨m,n,d⟩


end PhyslibElectromagnetism.Curved.SphericalWave
