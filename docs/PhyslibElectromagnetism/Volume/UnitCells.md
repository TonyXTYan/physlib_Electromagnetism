# Geometric references for periodic resonator cells

Module `PhyslibElectromagnetism.Volume.UnitCells`, source [`PhyslibElectromagnetism/Volume/UnitCells.lean`](../../../PhyslibElectromagnetism/Volume/UnitCells.lean).

SI with right-handed Cartesian axes. In metres, take a wire along x,
a planar split ring normal to y and a pair of perforated sheets normal
to z. The formulas concern ideal continuous geometry and a prescribed
current. They give neither an effective medium law nor a resonance fit.

### `PhyslibElectromagnetism.UnitCells.split_ring_moment`

The y-directed dipole moment in A m² of a thin loop in the xz plane
is I/2 times the integral of z dx − x dz. Assume constant signed current I
on x = R sin θ, z = R cos θ from α to 2π−α and a straight return across
the gap at z = R cos α. Physically R > 0 and 0 ≤ α < π/2. The chord is
an idealisation of the displacement-current return.

```lean
theorem PhyslibElectromagnetism.UnitCells.split_ring_moment (R α I : ℝ) :
  I / 2 *
      ((∫ (θ : ℝ) in α..2 * Real.pi - α,
          R * Real.cos θ * (R * Real.cos θ) - R * Real.sin θ * (-R * Real.sin θ)) +
        ∫ (_x : ℝ) in -R * Real.sin α..R * Real.sin α, R * Real.cos α) =
    I * R ^ 2 * (Real.pi - α + Real.sin α * Real.cos α)
```

### `PhyslibElectromagnetism.UnitCells.wire_fraction`

A straight wire of radius R spanning a cell in x has volume fraction
πR²/(pᵧ p_z), independent of the length represented along its axis.
Use non-overlapping cylinders and positive periods in metres.

```lean
theorem PhyslibElectromagnetism.UnitCells.wire_fraction (R x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
  (hz : 0 < z) : Real.pi * R ^ 2 * x / (x * y * z) = Real.pi * R ^ 2 / (y * z)
```

Hypotheses:

- `hx : 0 < x`
- `hy : 0 < y`
- `hz : 0 < z`

### `PhyslibElectromagnetism.UnitCells.fishnet_partition`

Partition of the sample volume for two perforated films. Each period
x by y has one aperture w by h per film. t is each film thickness and
s the continuous spacer thickness. The terms are metal, spacer and air.
Interpret as fractions for 0 < w < x and 0 < h < y.

```lean
theorem PhyslibElectromagnetism.UnitCells.fishnet_partition (x y w h t s : ℝ) (hx : 0 < x) (hy : 0 < y)
  (hd : 0 < 2 * t + s) :
  2 * t * (x * y - w * h) / (x * y * (2 * t + s)) + s / (2 * t + s) +
      2 * t * w * h / (x * y * (2 * t + s)) =
    1
```

Hypotheses:

- `hx : 0 < x`
- `hy : 0 < y`
- `hd : 0 < 2 * t + s`
