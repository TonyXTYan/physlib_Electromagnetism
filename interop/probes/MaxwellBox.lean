/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MaxwellLean.PhyslibBridge
import PhyslibAlpha.Electromagnetism.BoxChargeConservation

open Maxwell.PhyslibBridge
open scoped ContDiff Time

namespace PhyslibElectromagnetism.Interop

/-- The corrected rest-frame equations imply a balance of conduction current on
a coordinate box. The charge derivative is taken inside the integral. -/
theorem maxwell1873_box_current (M : Maxwell.Maxwell1873)
    (hrest : M.v = 0) (hμ : 0 < M.μ) (hk : 0 < M.k)
    (hA : M.A.ContDiff ∞) (hΨ : ContDiff ℝ ∞ M.Ψ)
    (he : ContDiff ℝ ∞ M.e) (hJ : M.J.ContDiff ∞)
    (t : Time) (a b : Fin 3 → ℝ) (hle : a ≤ b) :
    let c := (freeSpace M.μ M.k hμ hk).c
    (toLorentzCurrent c M.e M.J).boxOutwardCurrent c t a b =
      - ∫ x in Set.Icc a b, ∂ₜ (fun s => toP M.e s ⟨x⟩) t := by
  have h := (M.isExtrema hrest hμ hk hA hΨ he hJ).1
  simpa only [toLorentzCurrent_chargeDensity] using
    Electromagnetism.ThreeDimension.boxOutwardCurrent_eq _ _ t a b hle h
      (toEMPotential_contDiff _ hΨ hA) (toLorentzCurrent_contDiff _ he hJ)

end PhyslibElectromagnetism.Interop
