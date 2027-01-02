# A Coulomb field on a curved spherical chart

Module `PhyslibElectromagnetism.Curved.Radial`, source [`PhyslibElectromagnetism/Curved/Radial.lean`](../../../PhyslibElectromagnetism/Curved/Radial.lean).

For any lapse profile f in Physlib's static spherical ansatz, the product
gₜₜ gᵣᵣ is −1. The raised radial field and the volume density thus lose
all dependence on f. The time component of the potential follows the
a = 0 limit of EMKit's Kerr–Newman field. Coordinates are (t,r,θ,φ).

### `PhyslibElectromagnetism.Curved.Radial.potential`

Static electric potential A = −Q/r dt. All field statements exclude r = 0.

```lean
def PhyslibElectromagnetism.Curved.Radial.potential (Q : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (Q : ℝ) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = T₀ then -Q / radius x else 0
```

### `PhyslibElectromagnetism.Curved.Radial.radial`

A radial antisymmetric array specified by its rt entry.

```lean
def PhyslibElectromagnetism.Curved.Radial.radial (E : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def radial (E : ℝ) (i j : Idx) : ℝ :=
  (if i = R₁ ∧ j = T₀ then E else 0) - (if j = R₁ ∧ i = T₀ then E else 0)
```

### `PhyslibElectromagnetism.Curved.Radial.weight`

Positive metric volume factor on each regular spherical chart.

```lean
def PhyslibElectromagnetism.Curved.Radial.weight (x : SpaceTime) : ℝ
```

Definition:

```lean
def weight (x : SpaceTime 3) : ℝ := radius x ^ 2 * |Real.sin (polar x)|
```

### `PhyslibElectromagnetism.Curved.Radial.volume`

The spherical volume factor is computed from the covariant metric,
including where the time and radial coordinates exchange causal roles.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.volume
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime}
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S) :
  PhyslibElectromagnetism.Curved.Radial.weight x =
    √(-(Matrix.of (GeneralRelativity.Metrics.Spherical.gComp S x)).det)
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.Radial.homogeneous`

The C² potential yields the homogeneous equations throughout r ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.homogeneous {x : SpaceTime} (Q : ℝ)
  (hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0) :
  PhyslibElectromagnetism.Curved.closed
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q)) x
```

Hypotheses:

- `hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0`

### `PhyslibElectromagnetism.Curved.Radial.coulomb`

Differentiation of the potential gives the signed Coulomb field
Fᵣₜ = Q/r² wherever r ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.coulomb {x : SpaceTime} (Q : ℝ)
  (hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q) x =
    PhyslibElectromagnetism.Curved.Radial.radial
      (Q / GeneralRelativity.Metrics.Spherical.radius x ^ 2)
```

Hypotheses:

- `hr : GeneralRelativity.Metrics.Spherical.radius x ≠ 0`

### `PhyslibElectromagnetism.Curved.Radial.raised`

Both raised indices contribute a single minus sign independently
of the lapse on the regular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.raised
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime} (E : ℝ)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S) :
  PhyslibElectromagnetism.Curved.raise (GeneralRelativity.Metrics.Spherical.ginvComp S x)
      (PhyslibElectromagnetism.Curved.Radial.radial E) =
    PhyslibElectromagnetism.Curved.Radial.radial (-E)
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.Radial.density`

The radial electric flux density is independent of radius and lapse.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.density
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime} (Q : ℝ)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S) :
  PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
      (GeneralRelativity.Metrics.Spherical.ginvComp S)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q)) x =
    PhyslibElectromagnetism.Curved.Radial.radial
      (-Q * |Real.sin (GeneralRelativity.Metrics.Spherical.polar x)|)
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.Radial.maxwell`

Both source-free Maxwell equations on any regular chart of the
static spherical ansatz with lapse continuous at the given radius.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.maxwell
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime} (Q : ℝ)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q)) x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
            (GeneralRelativity.Metrics.Spherical.ginvComp S)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Radial.potential Q)))
          x j =
        0
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
