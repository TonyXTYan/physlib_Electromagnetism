# The Gauss charges of the Copson field

Module `PhyslibElectromagnetism.Curved.CopsonCharge`, source [`PhyslibElectromagnetism/Curved/CopsonCharge.lean`](../../../PhyslibElectromagnetism/Curved/CopsonCharge.lean).

The static test charge is on the axis at areal radius b > 2M.
Integrate the outward electric flux exactly on either side of b,
using z = cos θ. The inner flux fixes the homogeneous correction
uniquely within the Coulomb family. The outer charge then agrees
with q. The flux jump is a source check without assigning a value
to the field at the particle.

### `PhyslibElectromagnetism.Curved.Copson.enclosed`

Enclosed charge, the sphere integral of Fᵣₜ r² dΩ divided by 4π.
The azimuthal integral has already supplied a factor of 2π.

```lean
def PhyslibElectromagnetism.Curved.Copson.enclosed (M b q c r : ℝ) : ℝ
```

Definition:

```lean
def enclosed (M b q c r : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1, radial M b q c r z) / 2
```

### `PhyslibElectromagnetism.Curved.Copson.continuous_radial`

The radial flux is continuous in z up to either pole away from
the source. This also determines the polar limits of the force.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.continuous_radial {M b r z : ℝ} (q c : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  ContinuousAt (PhyslibElectromagnetism.Curved.Copson.radial M b q c r) z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.axis`

Along the source axis the denominator is exactly |r−b|.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.axis (M b r : ℝ) :
  PhyslibElectromagnetism.Curved.Copson.D M b r 1 = |r - b|
```

### `PhyslibElectromagnetism.Curved.Copson.inner`

Charge measured on every inner sphere. The uncorrected Copson
solution has spurious charge −qM/b on this side.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.inner {M b r : ℝ} (q c : ℝ) (hm : 0 < M) (hb : 2 * M < b)
  (hr : 2 * M < r) (hs : r < b) :
  PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = q / b * (c - M)
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < r`
- `hs : r < b`

### `PhyslibElectromagnetism.Curved.Copson.outer`

Charge measured on every outer sphere.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.outer {M b r : ℝ} (q c : ℝ) (hm : 0 < M) (hb : 2 * M < b)
  (hr : b < r) : PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = q / b * (c - M + b)
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : b < r`

### `PhyslibElectromagnetism.Curved.Copson.jump`

The field carries precisely the source charge across the jump,
independently of any background monopole.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.jump {M b r : ℝ} (q c : ℝ) {s : ℝ} (hm : 0 < M)
  (hb : 2 * M < b) (hr : 2 * M < r) (hs : r < b) (ht : b < s) :
  PhyslibElectromagnetism.Curved.Copson.enclosed M b q c s -
      PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r =
    q
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < r`
- `hs : r < b`
- `ht : b < s`

### `PhyslibElectromagnetism.Curved.Copson.neutral_iff`

A neutral hole or an outer flux equal to q each independently
select the Linet correction c = M within this family, for q ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.neutral_iff {M b r q c s : ℝ} (hm : 0 < M) (hb : 2 * M < b)
  (hq : q ≠ 0) (hr : 2 * M < r) (hs : r < b) (ht : b < s) :
  (PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = 0 ↔ c = M) ∧
    (PhyslibElectromagnetism.Curved.Copson.enclosed M b q c s = q ↔ c = M)
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hq : q ≠ 0`
- `hr : 2 * M < r`
- `hs : r < b`
- `ht : b < s`

### `PhyslibElectromagnetism.Curved.Copson.equipotential`

The corrected potential on the horizon is independent of latitude.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.equipotential {M b z : ℝ} (q : ℝ) (hm : 0 < M)
  (hb : 2 * M < b) (hz : z ≤ 1) :
  PhyslibElectromagnetism.Curved.Copson.scalar M b q M (2 * M) z = q / b
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hz : z ≤ 1`
