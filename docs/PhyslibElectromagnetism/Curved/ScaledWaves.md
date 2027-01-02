# Rescaling scattering states

Module `PhyslibElectromagnetism.Curved.ScaledWaves`, source [`PhyslibElectromagnetism/Curved/ScaledWaves.lean`](../../../PhyslibElectromagnetism/Curved/ScaledWaves.lean).

Scaling both radial quadratures by a real constant scales both
coordinate fields, as well as all four complex asymptotic traces.
The time and angular functions keep their normalisation.

### `PhyslibElectromagnetism.Curved.SphericalWave.scaled`

Scale the radial function alone.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.scaled (a : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) :
  PhyslibElectromagnetism.Curved.Scattering.Mode
```

Definition:

```lean
def scaled (a : ℝ) (m : Mode) : Mode := ⟨m.T, fun r => a * m.R r, m.time⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.scale`

The rescaled radial solutions have the corresponding scaled
incoming and outgoing amplitudes at both ends.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.scale {l : ℕ} {M ω : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B T R : ℂ}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R) (a : ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω
    (PhyslibElectromagnetism.Curved.SphericalWave.scaled a m)
    (PhyslibElectromagnetism.Curved.SphericalWave.scaled a n) (a • A) (a • B) (a • T) (a • R)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R`

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.scale`

The physical two-form scales exactly as the incoming trace.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.scale
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (a M : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) :
  c.field M (PhyslibElectromagnetism.Curved.SphericalWave.scaled a m)
      (PhyslibElectromagnetism.Curved.SphericalWave.scaled a n) =
    a • c.field M m n
```
