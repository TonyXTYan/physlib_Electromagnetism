# The Coulomb potential from TauCeti's fundamental solution

Module `PhyslibElectromagnetism.Interop.Coulomb`, source [`PhyslibElectromagnetism/Interop/Coulomb.lean`](../../../PhyslibElectromagnetism/Interop/Coulomb.lean).

Use the orthonormal coordinates of Physlib's spatial basis. The charge is stationary
and signed, the medium is free space and the Laplacian is the positive sum of second
derivatives. The value assigned by Lean at the pole has no physical significance.
The integral identity includes the source, even for a test function nonzero at the pole.

### `PhyslibElectromagnetism.coulombPotential`

Spatial representative of the scalar potential of a stationary charge at a.
Coordinates are in the orthonormal frame of `Space.basis`. With SI inputs the
potential off the pole is in volts.

```lean
def PhyslibElectromagnetism.coulombPotential (F : Electromagnetism.FreeSpace) (q : ℝ) (a : Space)
  (x : EuclideanSpace ℝ (Fin 3)) : ℝ
```

Definition:

```lean
noncomputable def coulombPotential (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q / F.ε₀ * TauCeti.newtonianKernel 3 (x - Space.basis.repr a)
```

### `PhyslibElectromagnetism.coulombPotential_repr`

In Physlib coordinates the kernel has precisely the normalisation used by
`threeDimPointParticle_scalarPotential`. At x = a both sides use Lean's inverse of zero.

```lean
theorem PhyslibElectromagnetism.coulombPotential_repr (F : Electromagnetism.FreeSpace) (q : ℝ)
  (a x : Space) :
  PhyslibElectromagnetism.coulombPotential F q a (Space.basis.repr x) =
    (q / (4 * Real.pi * F.ε₀)) • ‖x - a‖⁻¹
```

### `PhyslibElectromagnetism.coulombPotential_isDistBounded`

The pulled-back kernel defines a tempered distribution, including at the pole.

```lean
theorem PhyslibElectromagnetism.coulombPotential_isDistBounded (F : Electromagnetism.FreeSpace) (q : ℝ)
  (a : Space) :
  Space.IsDistBounded fun x => PhyslibElectromagnetism.coulombPotential F q a (Space.basis.repr x)
```

### `PhyslibElectromagnetism.pointParticle_scalarPotential_eq_coulombPotential`

Physlib's scalar potential of a stationary point charge is the constant-in-time
distribution induced by the translated and scaled TauCeti kernel.

```lean
theorem PhyslibElectromagnetism.pointParticle_scalarPotential_eq_coulombPotential
  (F : Electromagnetism.FreeSpace) (q : ℝ) (a : Space) :
  (Electromagnetism.TempDistElectromagneticPotential.scalarPotential F.c)
      (Electromagnetism.TempDistElectromagneticPotential.threeDimPointParticle F q a) =
    Space.constantTime
      (Space.distOfFunction
        (fun x => PhyslibElectromagnetism.coulombPotential F q a (Space.basis.repr x)) ⋯)
```

### `PhyslibElectromagnetism.integral_laplacian_mul_coulombPotential`

Weak Poisson equation in orthonormal coordinates. For a compactly supported C²
test function f the integral of Δf times the potential is −(q/ε₀) f(a).
No vanishing condition at the charge is needed.

```lean
theorem PhyslibElectromagnetism.integral_laplacian_mul_coulombPotential (F : Electromagnetism.FreeSpace)
  (q : ℝ) (a : Space) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
  (hc : HasCompactSupport f) :
  ∫ (x : EuclideanSpace ℝ (Fin 3)),
      Laplacian.laplacian f x * PhyslibElectromagnetism.coulombPotential F q a x =
    -(q / F.ε₀) * f (Space.basis.repr a)
```

Hypotheses:

- `hf : ContDiff ℝ 2 f`
- `hc : HasCompactSupport f`
