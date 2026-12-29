# The off-centre static Maxwell solution

Module `PhyslibElectromagnetism.Curved.CopsonMaxwell`, source [`PhyslibElectromagnetism/Curved/CopsonMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/CopsonMaxwell.lean).

Use the Schwarzschild metric from Physlib in (t,r,θ,φ), signature
(−,+,+,+), with G = c = 1 and Gaussian charge q. A static point charge
is at r = b, θ = 0. Away from the polar axes this file verifies both
four-dimensional vacuum Maxwell laws directly for the potential.
The coefficient c of the homogeneous electric mode is arbitrary.

### `PhyslibElectromagnetism.Curved.Copson.potential`

Covector potential A = −Φ dt in Schwarzschild coordinates.

```lean
def PhyslibElectromagnetism.Curved.Copson.potential (M b q c : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (M b q c : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = T₀ then -scalar M b q c (radius x) (Real.cos (polar x)) else 0
```

### `PhyslibElectromagnetism.Curved.Copson.electric`

A purely electric two-form encoded by its rt and θt components.

```lean
def PhyslibElectromagnetism.Curved.Copson.electric (E B : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def electric (E B : ℝ) (i j : Idx) : ℝ :=
  (if j = T₀ then if i = R₁ then E else if i = P₂ then B else 0 else 0) -
  (if i = T₀ then if j = R₁ then E else if j = P₂ then B else 0 else 0)
```

### `PhyslibElectromagnetism.Curved.Copson.regular_square`

On a Schwarzschild exterior with positive sine of the polar angle
the separation is strictly positive, even on the sphere r = b.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.regular_square {x : SpaceTime} {M b : ℝ} (hm : 0 < M)
  (hb : 2 * M < b) (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  0 <
    PhyslibElectromagnetism.Curved.Copson.square M b (GeneralRelativity.Metrics.Spherical.radius x)
      (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`

### `PhyslibElectromagnetism.Curved.Copson.homogeneous`

Bianchi identity for the electrostatic potential, including the
coordinate axis away from the singular point.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.homogeneous {x : SpaceTime} {M b : ℝ} (q c : ℝ)
  (hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0)
  (hd :
    0 <
      PhyslibElectromagnetism.Curved.Copson.square M b
        (GeneralRelativity.Metrics.Spherical.radius x)
        (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))) :
  PhyslibElectromagnetism.Curved.closed
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Copson.potential M b q c))
    x
```

Hypotheses:

- `hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0`
- `hd : 0 < PhyslibElectromagnetism.Curved.Copson.square M b (GeneralRelativity.Metrics.Spherical.radius x) (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))`

### `PhyslibElectromagnetism.Curved.Copson.field_eq`

The radial and polar components follow by differentiating −Φ.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.field_eq {x : SpaceTime} {M b : ℝ} (q c : ℝ)
  (hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0)
  (hd :
    0 <
      PhyslibElectromagnetism.Curved.Copson.square M b
        (GeneralRelativity.Metrics.Spherical.radius x)
        (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Copson.potential M b q c) x =
    PhyslibElectromagnetism.Curved.Copson.electric
      (PhyslibElectromagnetism.Curved.Copson.radial M b q c
          (GeneralRelativity.Metrics.Spherical.radius x)
          (Real.cos (GeneralRelativity.Metrics.Spherical.polar x)) /
        GeneralRelativity.Metrics.Spherical.radius x ^ 2)
      (q / b *
          ((GeneralRelativity.Metrics.Spherical.radius x - 2 * M) * (b * (b - 2 * M)) /
            PhyslibElectromagnetism.Curved.Copson.D M b
                (GeneralRelativity.Metrics.Spherical.radius x)
                (Real.cos (GeneralRelativity.Metrics.Spherical.polar x)) ^
              3) *
        Real.sin (GeneralRelativity.Metrics.Spherical.polar x))
```

Hypotheses:

- `hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0`
- `hd : 0 < PhyslibElectromagnetism.Curved.Copson.square M b (GeneralRelativity.Metrics.Spherical.radius x) (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))`

### `PhyslibElectromagnetism.Curved.Copson.density`

Density of contravariant field components in the regular exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.density {x : SpaceTime} {M b : ℝ} (q c : ℝ) (hm : 0 < M)
  (hb : 2 * M < b) (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
      (GeneralRelativity.Metrics.Spherical.ginvComp
        (GeneralRelativity.Metrics.Spherical.schwarzschild M))
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Copson.potential M b q c))
      x =
    PhyslibElectromagnetism.Curved.Copson.electric
      (-(Real.sin (GeneralRelativity.Metrics.Spherical.polar x) *
          PhyslibElectromagnetism.Curved.Copson.radial M b q c
            (GeneralRelativity.Metrics.Spherical.radius x)
            (Real.cos (GeneralRelativity.Metrics.Spherical.polar x))))
      (-PhyslibElectromagnetism.Curved.Copson.meridional M b q
          (GeneralRelativity.Metrics.Spherical.radius x)
          (Real.cos (GeneralRelativity.Metrics.Spherical.polar x)))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`

### `PhyslibElectromagnetism.Curved.Copson.maxwell`

Both vacuum Maxwell laws hold in Physlib's Schwarzschild metric
for every regular exterior point with sin θ > 0, including r = b.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.maxwell {x : SpaceTime} {M b : ℝ} (q c : ℝ) (hm : 0 < M)
  (hb : 2 * M < b) (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Copson.potential M b q c))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
            (GeneralRelativity.Metrics.Spherical.ginvComp
              (GeneralRelativity.Metrics.Spherical.schwarzschild M))
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Copson.potential M b q c)))
          x j =
        0
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
