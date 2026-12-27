# Edge voltages, face fluxes and dielectric averages

Module `PhyslibElectromagnetism.Volume.Geometry`, source [`PhyslibElectromagnetism/Volume/Geometry.lean`](../../../PhyslibElectromagnetism/Volume/Geometry.lean).

Use real instantaneous fields in a stationary right-handed SI coordinate
system. Integrate a tangential electric field along an oriented edge or a
normal magnetic induction over a rectangular face. Lengths in metres give
volts and webers respectively. The interpolation assumptions apply within
a smooth region. Across a dielectric boundary the energy identity below
uses a common tangential electric field.

### `PhyslibElectromagnetism.Geometry.edge_voltage`

An affine field component in V/m integrates exactly by its midpoint
value times the oriented edge length. The algebra also allows reversal.

```lean
theorem PhyslibElectromagnetism.Geometry.edge_voltage (a b u v : ℝ) :
  ∫ (x : ℝ) in u..v, a + b * x = (v - u) * (a + b * ((u + v) / 2))
```

### `PhyslibElectromagnetism.Geometry.face_flux`

On a face oriented by +x followed by +y, assume a bilinear normal
induction in tesla. Multiplying the centre value by the oriented area
gives the exact magnetic flux.

```lean
theorem PhyslibElectromagnetism.Geometry.face_flux (a b c d u v r s : ℝ) :
  ∫ (x : ℝ) in u..v, ∫ (y : ℝ) in r..s, a + b * x + (c + d * x) * y =
    (v - u) * (s - r) * (a + b * ((u + v) / 2) + (c + d * ((u + v) / 2)) * ((r + s) / 2))
```

### `PhyslibElectromagnetism.Geometry.tangential_energy`

An air and dielectric dual volume with material fraction f in [0,1]
and positive relative permittivity ε. If the tangential E in V/m is
uniform, the positive arithmetic mixture stores exactly the sum of the
two energies. V is the total volume in m³ and ε₀ the vacuum permittivity.

```lean
theorem PhyslibElectromagnetism.Geometry.tangential_energy (f ε E V ε₀ : ℝ) (hf : 0 ≤ f) (hl : f ≤ 1)
  (he : 0 < ε) :
  0 < 1 + (ε - 1) * f ∧
    ε₀ * (1 + (ε - 1) * f) * E ^ 2 * V / 2 =
      ε₀ * E ^ 2 * ((1 - f) * V) / 2 + ε₀ * ε * E ^ 2 * (f * V) / 2
```

Hypotheses:

- `hf : 0 ≤ f`
- `hl : f ≤ 1`
- `he : 0 < ε`
