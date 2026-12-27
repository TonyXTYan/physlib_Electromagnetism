/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms
import PhyslibElectromagnetism
import PhyslibQuantumMechanics
import PhyslibQuantumOptics
import PhysLibRelativity
import PhyslibStatisticalMechanics

/-!
# One radiation mode across the physics libraries

Use the same speed of light in the wave and boost. The input beam travels
along +x. Its frequency is angular in the field models and ordinary in the
ensemble. The energy gap is measured from the vacuum. We transform the
wave vector only, with no assumption about a boosted thermal distribution.
-/

namespace PhyslibInterop

open Constants Electromagnetism Lorentz LorentzGroup Real
open PhyslibQuantumMechanics.Bragg PhysLibRelativity.SR
open PhyslibStatisticalMechanics.PhotonMode
open PhyslibColdAtoms.Scattering

/-- Convert a positive angular frequency in the chosen units to cycles per unit time. -/
noncomputable def ordinary (ω : ℝ) (h : 0 < ω) : Frequency :=
  ⟨⟨ω / (2 * π), by positivity⟩⟩

/-- The spacing of the quantised oscillator at angular frequency ω. -/
theorem gap_ordinary (ω : ℝ) (h : 0 < ω) :
    gap (ordinary ω h) = (ℏ : ℝ) * ω := by
  rw [gap_eq_hbar_mul]
  change (ℏ : ℝ) * (2 * π * (ω / (2 * π))) = _
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]

/-- The spacing of a beam's radiation mode acquires precisely the axial
Doppler factor. The boosted frequency is read off the time component of
the transformed wave vector, with β positive for a boost along the beam. -/
theorem boosted_gap (F : FreeSpace) (b : HarmonicBeam) {β : ℝ} (hβ : |β| < 1) :
    let K := PlaneWave.waveVector F (b.omega F) (d := 3) ⟨Space.basis 0, by simp⟩
    let ω' := (F.c : ℝ) * (boost (0 : Fin 3) β hβ • K) (Sum.inl 0)
    ∃ h' : 0 < ω', gap (ordinary ω' h') =
      √((1 - β) / (1 + β)) * gap (ordinary (b.omega F) (b.omega_pos F)) := by
  have h := PlaneWave.boost_observables (d := 3) F (b.omega F)
    ⟨Space.basis 0, by simp⟩ 0 hβ (b.omega_pos F)
  refine ⟨mul_pos F.c.val_pos h.2.1, ?_⟩
  rw [gap_ordinary, gap_ordinary, h.2.2.1]
  simp [γ_mul_one_sub hβ]
  ring

/-- In units c = 1 the two samples of the unit beam give the electric phasor
of the Quantum Optics example with time factor exp(−it). The cyclic change of
coordinates sends the beam's +x propagation to +z and y polarisation to x. -/
theorem carrier_eq_phasor (F : FreeSpace) (hc : F.c.val = 1) (r : Space 3) (t : ℝ) :
    let b : HarmonicBeam := ⟨1, 1, 0, zero_lt_one⟩
    b.carrier F r t =
      PhyslibQuantumOptics.unitPlaneWave.E ![r 1, r 2, r 0] 0 * ph (-t) := by
  dsimp only
  rw [HarmonicBeam.carrier_eq]
  simp [HarmonicBeam.phase, HarmonicBeam.omega, hc, PhyslibQuantumOptics.unitPlaneWave,
    MaxwellHelmholtz.planeWaveField, MaxwellHelmholtz.planeWaveScalar, Fin.sum_univ_succ,
    ph, ← Complex.exp_add]
  congr 1
  ring

/-- The momentum ℏk in the beam direction supplies a carrier for the Cold
Atoms dispersion model, without assumptions on the atom's coupling. -/
theorem beam_vacuumPhoton (F : FreeSpace) (b : HarmonicBeam) :
    VacuumPhoton F (ℏ : ℝ) (((ℏ : ℝ) * b.k) • Space.basis.repr (Space.basis (0 : Fin 3)))
      (b.omega F) := by
  refine vacuumPhoton_iff.mpr ⟨ℏ_pos, b.omega_pos F, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ℏ_pos b.k_pos),
    LinearIsometryEquiv.norm_map]
  simp [HarmonicBeam.omega]
  field_simp [ℏ_ne_zero]

/-- Every vacuum photon in the scattering model gives an oscillator whose
level spacing is c‖q‖. No choice of local photon frame appears in the result. -/
theorem photon_gap {F : FreeSpace} {q : Space3} {ω : ℝ}
    (h : VacuumPhoton F (ℏ : ℝ) q ω) :
    ∃ hω : 0 < ω, gap (ordinary ω hω) = (F.c : ℝ) * ‖q‖ := by
  obtain ⟨_, hω, hw⟩ := vacuumPhoton_iff.mp h
  refine ⟨hω, ?_⟩
  rw [gap_ordinary, hw]
  field_simp [ℏ_ne_zero]

end PhyslibInterop
