/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MaxwellHelmholtz.MagneticHelmholtz
import Physlib.Electromagnetism.Dynamics.Basic

namespace PhyslibElectromagnetism.Interop

/-- Matching the two electromagnetic constants gives the Physlib vacuum wave number. -/
theorem phasor_waveNumberSq (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem)
    (F : Electromagnetism.FreeSpace) (hε : M.ε = F.ε₀) (hμ : M.μ = F.μ₀) :
    M.waveNumberSq = (((M.ω / (F.c : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [MaxwellHelmholtz.FreeSpaceMaxwellSystem.waveNumberSq, hε, hμ, div_pow, F.c_sq,
    one_div, div_inv_eq_mul]
  congr 1
  ring

/-- Electric and magnetic phasors obey Helmholtz with the same coefficient (ω/c)². -/
theorem vacuum_phasor_helmholtz (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem)
    (F : Electromagnetism.FreeSpace) (hε : M.ε = F.ε₀) (hμ : M.μ = F.μ₀)
    (hE : ∀ y, MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.E y)
    (hH : ∀ y, MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.H y)
    (x : MaxwellHelmholtz.Space) :
    let k2 := (((M.ω / (F.c : ℝ)) ^ 2 : ℝ) : ℂ)
    MaxwellHelmholtz.vectorLaplacian M.E x + k2 • M.E x = 0 ∧
    MaxwellHelmholtz.vectorLaplacian M.H x + k2 • M.H x = 0 := by
  dsimp only
  rw [← phasor_waveNumberSq M F hε hμ]
  exact ⟨M.electricField_helmholtz x hE (fun i => (hH x i).differentiableAt (by norm_num)),
    M.magneticField_helmholtz x hH (fun i => (hE x i).differentiableAt (by norm_num))⟩

end PhyslibElectromagnetism.Interop
