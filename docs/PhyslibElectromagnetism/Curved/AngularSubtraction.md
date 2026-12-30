# Angular singular subtraction on the Schwarzschild source sphere

Module `PhyslibElectromagnetism.Curved.AngularSubtraction`, source [`PhyslibElectromagnetism/Curved/AngularSubtraction.lean`](../../../PhyslibElectromagnetism/Curved/AngularSubtraction.lean).

At fixed areal radius b let s = √(2−2 cos θ) be the dimensionless
chordal distance on the unit sphere. In the radial component of the
physical force, the pole is proportional to 1/s. We determine its
coefficient directly from the off-axis Maxwell solution. Removing
only that term gives the same finite part as symmetric radial splitting.
On the photon sphere the coefficient vanishes.

### `PhyslibElectromagnetism.Curved.Copson.chordScale`

The nonvanishing factor of D on the source sphere.

```lean
def PhyslibElectromagnetism.Curved.Copson.chordScale (M b s : ℝ) : ℝ
```

Definition:

```lean
def chordScale (M b s : ℝ) := Real.sqrt (b*(b-2*M) + M^2 * s^2/4)
```

### `PhyslibElectromagnetism.Curved.Copson.chordProfile`

Smooth numerator of the singular part of the angular force.

```lean
def PhyslibElectromagnetism.Curved.Copson.chordProfile (M b s : ℝ) : ℝ
```

Definition:

```lean
def chordProfile (M b s : ℝ) := (b*(b-2*M) + M^2*s^2/2) / chordScale M b s -
  b^2*(b-2*M)*(b-M) / (2 * chordScale M b s ^ 3)
```

### `PhyslibElectromagnetism.Curved.Copson.pole`

Coefficient of the 1/s singularity in the measured radial force.

```lean
def PhyslibElectromagnetism.Curved.Copson.pole (M b q : ℝ) : ℝ
```

Definition:

```lean
def pole (M b q : ℝ) := q^2 / b^3 * (b*(b-3*M) / (2 * Real.sqrt (b*(b-2*M))))
```

### `PhyslibElectromagnetism.Curved.Copson.transverse`

Radial force sampled off-axis at fixed areal radius b.

```lean
def PhyslibElectromagnetism.Curved.Copson.transverse (M b q c s : ℝ) : ℝ
```

Definition:

```lean
def transverse (M b q c s : ℝ) := localForce M b q c b (Real.arccos (1-s^2/2))
```

### `PhyslibElectromagnetism.Curved.Copson.positive_scale`

The angular denominator remains positive even at s = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.positive_scale {M b : ℝ} (hM : 0 < M) (hb : 2 * M < b)
  (s : ℝ) : 0 < PhyslibElectromagnetism.Curved.Copson.chordScale M b s
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.transverse_eq`

Exact measured force on the punctured source sphere.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.transverse_eq {M b s : ℝ} (q c : ℝ) (hM : 0 < M)
  (hb : 2 * M < b) (hs : 0 < s) (hu : s < 2) :
  PhyslibElectromagnetism.Curved.Copson.transverse M b q c s =
    q ^ 2 / b ^ 3 * (c + PhyslibElectromagnetism.Curved.Copson.chordProfile M b s / s)
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`
- `hs : 0 < s`
- `hu : s < 2`

### `PhyslibElectromagnetism.Curved.Copson.chord_leading`

The value at zero fixes the coefficient of the angular pole.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.chord_leading {M b : ℝ} (q : ℝ) (hM : 0 < M)
  (hb : 2 * M < b) :
  q ^ 2 / b ^ 3 * PhyslibElectromagnetism.Curved.Copson.chordProfile M b 0 =
    PhyslibElectromagnetism.Curved.Copson.pole M b q
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.transverse_limit`

Only the leading angular pole must be removed. The limit of the
subtracted force is q²c/b³, also obtained by radial splitting.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.transverse_limit {M b : ℝ} (q c : ℝ) (hM : 0 < M)
  (hb : 2 * M < b) :
  Filter.Tendsto
    (fun s =>
      PhyslibElectromagnetism.Curved.Copson.transverse M b q c s -
        PhyslibElectromagnetism.Curved.Copson.pole M b q / s)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (q ^ 2 * c / b ^ 3))
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.photon_limit`

At b = 3M the radial force has a finite transverse limit without
subtraction. This statement concerns only the radial component.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.photon_limit {M : ℝ} (q c : ℝ) (hM : 0 < M) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.transverse M (3 * M) q c)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (q ^ 2 * c / (3 * M) ^ 3))
```

Hypotheses:

- `hM : 0 < M`
