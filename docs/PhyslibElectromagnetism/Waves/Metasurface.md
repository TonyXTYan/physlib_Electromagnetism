# Symmetry and flux at a planar reflector

Module `PhyslibElectromagnetism.Waves.Metasurface`, source [`PhyslibElectromagnetism/Waves/Metasurface.lean`](../../../PhyslibElectromagnetism/Waves/Metasurface.lean).

Assume normal incidence and real scalar aperture weights for the twin-beam
result. The positive Fourier kernel corresponds to outgoing exp(−ik·r)
with time factor exp(+iωt). Positions are in metres and transverse
wavenumbers in radians per metre. Include any common even cell envelope
in the weights for a fixed pair of directions.

The separate TE power identity uses right-handed Cartesian coordinates,
unit incident tangential E along +y towards z = 0 from above, and
H along +x in units of the incident E divided by the medium impedance.
The medium is homogeneous and lossless. Power is normalised to the
normal-incidence flux, before dividing by the incident direction cosine.

### `PhyslibElectromagnetism.Metasurface.intensity`

Squared Fourier amplitude for n real samples.

```lean
def PhyslibElectromagnetism.Metasurface.intensity {n : ℕ} (x a : Fin n → ℝ) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def intensity {n : ℕ} (x a : Fin n → ℝ) (k : ℝ) : ℝ :=
  (∑ j, a j * cos (k * x j)) ^ 2 + (∑ j, a j * sin (k * x j)) ^ 2
```

### `PhyslibElectromagnetism.Metasurface.twin_beam`

A real mask, including any zero/π code, cannot favour one of a pair
of opposite transverse wavenumbers at normal incidence.

```lean
theorem PhyslibElectromagnetism.Metasurface.twin_beam {n : ℕ} (x a : Fin n → ℝ) (k : ℝ) :
  PhyslibElectromagnetism.Metasurface.intensity x a (-k) =
    PhyslibElectromagnetism.Metasurface.intensity x a k
```

### `PhyslibElectromagnetism.Metasurface.specular_work`

The incident harmonic of a TE boundary has reflection coefficient
r + i s and common incident/reflected direction cosine q. The tangential
work equals incident minus reflected normal flux.

```lean
theorem PhyslibElectromagnetism.Metasurface.specular_work (q r s : ℝ) :
  (1 + r) * (q * (1 - r)) + s * (-q * s) = q - q * (r ^ 2 + s ^ 2)
```

### `PhyslibElectromagnetism.Metasurface.outgoing_work`

For any outgoing non-incident harmonic with E = r + i s and complex
direction cosine q − i b, H = −(q − i b) E. Evanescent orders have q = 0
and contribute no normal real power even for nonzero decay b.

```lean
theorem PhyslibElectromagnetism.Metasurface.outgoing_work (q b r s : ℝ) :
  r * (-q * r - b * s) + s * (-q * s + b * r) = -q * (r ^ 2 + s ^ 2)
```

### `PhyslibElectromagnetism.Metasurface.sheet_work`

A sheet admittance g + i b absorbs only through its real part g.
Both components are normalised by the medium wave admittance.

```lean
theorem PhyslibElectromagnetism.Metasurface.sheet_work (g b r s : ℝ) :
  r * (g * r - b * s) + s * (g * s + b * r) = g * (r ^ 2 + s ^ 2)
```
