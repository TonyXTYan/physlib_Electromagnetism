# Directivity of a short electric dipole

Module `PhyslibElectromagnetism.Radiation.Dipole`, source [`PhyslibElectromagnetism/Radiation/Dipole.lean`](../../../PhyslibElectromagnetism/Radiation/Dipole.lean).

Assume the radiation-zone field of one linearly polarised Hertzian dipole in
homogeneous isotropic lossless space. Remove the common nonzero complex scale
and use the transverse projection of the unit dipole axis p along a unit ray u.
Power per steradian is then normalised to the broadside value. The polar angle
θ in radians is measured from p. No near-field, source singularity or finite
wire model is included. The projection law is the input to this calculation.

### `PhyslibElectromagnetism.Dipole.transverse`

Dimensionless electric far-field factor for real Cartesian axes p and u.

```lean
def PhyslibElectromagnetism.Dipole.transverse (p u : Fin 3 → ℝ) : Fin 3 → ℝ
```

Definition:

```lean
noncomputable def transverse (p u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  p - (p ⬝ᵥ u) • u
```

### `PhyslibElectromagnetism.Dipole.perpendicular`

For a unit observation direction the projected field is transverse.

```lean
theorem PhyslibElectromagnetism.Dipole.perpendicular (p u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
  PhyslibElectromagnetism.Dipole.transverse p u ⬝ᵥ u = 0
```

Hypotheses:

- `hu : u ⬝ᵥ u = 1`

### `PhyslibElectromagnetism.Dipole.pattern`

Normalised power as a function of polar angle, independent of azimuth.

```lean
def PhyslibElectromagnetism.Dipole.pattern (θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pattern (θ : ℝ) : ℝ := sin θ ^ 2
```

### `PhyslibElectromagnetism.Dipole.projection_power`

Unit dipole and ray with mutual angle θ give the sine-squared intensity.

```lean
theorem PhyslibElectromagnetism.Dipole.projection_power (p u : Fin 3 → ℝ) (θ : ℝ) (hp : p ⬝ᵥ p = 1)
  (hu : u ⬝ᵥ u = 1) (hθ : p ⬝ᵥ u = Real.cos θ) :
  PhyslibElectromagnetism.Dipole.transverse p u ⬝ᵥ PhyslibElectromagnetism.Dipole.transverse p u =
    PhyslibElectromagnetism.Dipole.pattern θ
```

Hypotheses:

- `hp : p ⬝ᵥ p = 1`
- `hu : u ⬝ᵥ u = 1`
- `hθ : p ⬝ᵥ u = Real.cos θ`

### `PhyslibElectromagnetism.Dipole.broadside_peak`

Broadside attains the global maximum. The two axial directions are nulls.

```lean
theorem PhyslibElectromagnetism.Dipole.broadside_peak (θ : ℝ) :
  0 ≤ PhyslibElectromagnetism.Dipole.pattern θ ∧
    PhyslibElectromagnetism.Dipole.pattern θ ≤ 1 ∧
      PhyslibElectromagnetism.Dipole.pattern (Real.pi / 2) = 1 ∧
        PhyslibElectromagnetism.Dipole.pattern 0 = 0 ∧
          PhyslibElectromagnetism.Dipole.pattern Real.pi = 0
```

### `PhyslibElectromagnetism.Dipole.mean`

Mean over solid angle. Azimuth integration contributes 2π to the
integral over 4π steradians. The factor sin θ is the polar area weight.

```lean
def PhyslibElectromagnetism.Dipole.mean : ℝ
```

Definition:

```lean
noncomputable def mean : ℝ :=
  (∫ θ in (0 : ℝ)..π, pattern θ * sin θ) / 2
```

### `PhyslibElectromagnetism.Dipole.mean_eq`

The exact normalised spherical mean is two thirds.

```lean
theorem PhyslibElectromagnetism.Dipole.mean_eq : PhyslibElectromagnetism.Dipole.mean = 2 / 3
```

### `PhyslibElectromagnetism.Dipole.directivity`

Peak linear directivity is three halves, independent of the removed scale.

```lean
theorem PhyslibElectromagnetism.Dipole.directivity :
  PhyslibElectromagnetism.Dipole.pattern (Real.pi / 2) / PhyslibElectromagnetism.Dipole.mean = 3 / 2
```
