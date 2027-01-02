# A family of oblique plane waves

Module `PhyslibElectromagnetism.Optics.PlaneWave`, source [`PhyslibElectromagnetism/Optics/PlaneWave.lean`](../../../PhyslibElectromagnetism/Optics/PlaneWave.lean).

Use the Cartesian xz plane of incidence, E along y and peak phasors with
exp(−iωt). The medium has unit permittivity and permeability in the chosen
units. Wave numbers are in rad/m and angular frequency in rad/s.

### `PhyslibElectromagnetism.PlaneWave.oblique`

Any nonzero frequency with u² + v² = ω² gives real harmonic quadratures
solving all four Maxwell equations everywhere. The cosine electric field
at the origin is nonzero. The choice (u,v,ω) = (3,4,5) is oblique.

```lean
theorem PhyslibElectromagnetism.PlaneWave.oblique (u v ω : ℝ) (hω : ω ≠ 0) (hd : u ^ 2 + v ^ 2 = ω ^ 2) :
  ∃ A B C D,
    A 0 ≠ 0 ∧
      ∀ (x : Space),
        PhyslibElectromagnetism.Maxwell3D.laws 1 1 (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
            (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x ∧
          PhyslibElectromagnetism.Paraxial.plane ![u, 0, v] A B x ∧
            PhyslibElectromagnetism.Paraxial.plane ![u, 0, v] C D x
```

Hypotheses:

- `hω : ω ≠ 0`
- `hd : u ^ 2 + v ^ 2 = ω ^ 2`

### `PhyslibElectromagnetism.PlaneWave.three_four_five`

Concrete nonzero witness at the origin for the hypotheses of
`Paraxial.dispersion` at an oblique angle.

```lean
theorem PhyslibElectromagnetism.PlaneWave.three_four_five :
  ∃ A B C D,
    PhyslibElectromagnetism.Maxwell3D.laws 1 1 (PhyslibElectromagnetism.Maxwell3D.instant 5 A B)
        (PhyslibElectromagnetism.Maxwell3D.instant 5 C D) 0 ∧
      PhyslibElectromagnetism.Paraxial.plane ![3, 0, 4] A B 0 ∧
        PhyslibElectromagnetism.Paraxial.plane ![3, 0, 4] C D 0 ∧ A 0 ≠ 0
```
