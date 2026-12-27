/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Coelestis.Electromagnetism.CoulombCenteredSphereFlux
import PhyslibElectromagnetism.Interop.Coulomb

namespace PhyslibElectromagnetism.Interop

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

/-- With the charge at the origin, the outward Coulomb flux through a centred sphere
times f(0) cancels the weak Laplacian of the potential tested against f. The surface
integral uses a radial pullback and the volume integral includes the singular source.
This identifies the two normalisations without taking a distributional trace. -/
theorem sphere_flux_add_weak_laplacian (F : Electromagnetism.FreeSpace) (q r : ℝ)
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      r ^ 2 * ⟪(q / (4 * Real.pi * F.ε₀ * ‖r • n.val‖ ^ 3)) • (r • n.val), n.val⟫
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) * f 0 +
    (∫ x, Δ f x * coulombPotential F q 0 x) = 0 := by
  rw [Coelestis.Electromagnetism.coulomb_centered_sphere_flux q F.ε₀ r F.ε₀_pos hr,
    integral_laplacian_mul_coulombPotential F q 0 hf hc, map_zero, neg_mul, add_neg_cancel]

end PhyslibElectromagnetism.Interop
