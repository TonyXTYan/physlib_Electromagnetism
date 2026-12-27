/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Electromagnetism.PointParticle.ThreeDimension
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian

/-!
# The Coulomb potential from TauCeti's fundamental solution

Use the orthonormal coordinates of Physlib's spatial basis. The charge is stationary
and signed, the medium is free space and the Laplacian is the positive sum of second
derivatives. The value assigned by Lean at the pole has no physical significance.
The integral identity includes the source, even for a test function nonzero at the pole.
-/

namespace PhyslibElectromagnetism

open Electromagnetism Electromagnetism.TempDistElectromagneticPotential
open MeasureTheory Laplacian

variable (F : FreeSpace) (q : ℝ) (a : Space 3)

/-- Spatial representative of the scalar potential of a stationary charge at a.
Coordinates are in the orthonormal frame of `Space.basis`. With SI inputs the
potential off the pole is in volts. -/
noncomputable def coulombPotential (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q / F.ε₀ * TauCeti.newtonianKernel 3 (x - Space.basis.repr a)

/-- In Physlib coordinates the kernel has precisely the normalisation used by
`threeDimPointParticle_scalarPotential`. At x = a both sides use Lean's inverse of zero. -/
theorem coulombPotential_repr (x : Space 3) :
    coulombPotential F q a (Space.basis.repr x) =
      (q / (4 * Real.pi * F.ε₀)) • ‖x - a‖⁻¹ := by
  rw [coulombPotential, ← map_sub, TauCeti.newtonianKernel_three,
    LinearIsometryEquiv.norm_map, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The pulled-back kernel defines a tempered distribution, including at the pole. -/
theorem coulombPotential_isDistBounded :
    Space.IsDistBounded (fun x : Space 3 => coulombPotential F q a (Space.basis.repr x)) := by
  simp_rw [coulombPotential_repr]
  exact (Space.IsDistBounded.inv_shift _).const_mul_fun _

/-- Physlib's scalar potential of a stationary point charge is the constant-in-time
distribution induced by the translated and scaled TauCeti kernel. -/
theorem pointParticle_scalarPotential_eq_coulombPotential :
    (threeDimPointParticle F q a).scalarPotential F.c =
      Space.constantTime (Space.distOfFunction
        (fun x => coulombPotential F q a (Space.basis.repr x))
        (coulombPotential_isDistBounded F q a)) := by
  rw [threeDimPointParticle_scalarPotential]
  congr 2
  funext x
  exact (coulombPotential_repr F q a x).symm

/-- Weak Poisson equation in orthonormal coordinates. For a compactly supported C²
test function f the integral of Δf times the potential is −(q/ε₀) f(a).
No vanishing condition at the charge is needed. -/
theorem integral_laplacian_mul_coulombPotential
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Δ f x * coulombPotential F q a x = -(q / F.ε₀) * f (Space.basis.repr a) := by
  simp_rw [coulombPotential, mul_left_comm _ (q / F.ε₀)]
  rw [integral_const_mul,
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (by decide) (by decide) hf hc,
    mul_neg, neg_mul]

end PhyslibElectromagnetism
