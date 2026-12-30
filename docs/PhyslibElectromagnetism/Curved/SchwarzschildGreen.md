# The retarded spin-one multipole kernel on Schwarzschild

Module `PhyslibElectromagnetism.Curved.SchwarzschildGreen`, source [`PhyslibElectromagnetism/Curved/SchwarzschildGreen.lean`](../../../PhyslibElectromagnetism/Curved/SchwarzschildGreen.lean).

Use the tortoise phase and the Maxwell barrier already derived for
scattering. In G = c = 1 the source radius b and observation radius r
are both greater than 2M. The inverse tortoise map exists everywhere
on the real line. The barrier peak gives an explicit global majorant,
so no assumed radial propagator or unproved convergence input is needed.

This is a Green function for one reduced radiative multipole, with
source measure dt dr*. It is not a spacetime vector Green bitensor.

### `PhyslibElectromagnetism.Curved.NullGreen.onto`

Every finite tortoise coordinate lies in the exterior image.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.onto {M : ℝ} (hM : 0 < M) (x : ℝ) :
  ∃ r, 2 * M < r ∧ PhyslibElectromagnetism.Curved.Interaction.phase M 1 r = x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.areal`

Exterior areal radius as a function of tortoise distance.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.areal (M x : ℝ) : ℝ
```

Definition:

```lean
def areal (M x : ℝ) := if h : 0 < M then (onto h x).choose else x
```

### `PhyslibElectromagnetism.Curved.NullGreen.areal_spec`

Right inverse with its physical range.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.areal_spec {M : ℝ} (hM : 0 < M) (x : ℝ) :
  2 * M < PhyslibElectromagnetism.Curved.NullGreen.areal M x ∧
    PhyslibElectromagnetism.Curved.Interaction.phase M 1
        (PhyslibElectromagnetism.Curved.NullGreen.areal M x) =
      x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.areal_phase`

The inverse recovers each exterior point.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.areal_phase {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.NullGreen.areal M
      (PhyslibElectromagnetism.Curved.Interaction.phase M 1 r) =
    r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.NullGreen.areal_lipschitz`

The inverse map is non-expansive in the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.areal_lipschitz {M : ℝ} (hM : 0 < M) :
  LipschitzWith 1 (PhyslibElectromagnetism.Curved.NullGreen.areal M)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.areal_deriv`

The tortoise Jacobian is the physical lapse function f.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.areal_deriv {M : ℝ} (hM : 0 < M) (x : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.NullGreen.areal M)
    ((GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn
      (PhyslibElectromagnetism.Curved.NullGreen.areal M x))
    x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.barrier`

Spin-one Regge–Wheeler potential in tortoise coordinates.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.barrier (M : ℝ) (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
def barrier (M : ℝ) (l : ℕ) (x : ℝ) :=
  eigen l * (schwarzschild M).metricFn (areal M x) / areal M x ^ 2
```

### `PhyslibElectromagnetism.Curved.NullGreen.barrier_continuous`

The barrier is continuous over the full tortoise line.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.barrier_continuous {M : ℝ} (hM : 0 < M) (l : ℕ) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.barrier M l)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.barrier_bound`

The peak at r = 3M bounds the coefficient in the null equation.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.barrier_bound {M : ℝ} {l : ℕ} (hM : 0 < M) (hl : 0 < l) :
  PhyslibElectromagnetism.Curved.NullGreen.Bounded
    (PhyslibElectromagnetism.Curved.NullGreen.barrier M l)
    (PhyslibElectromagnetism.Curved.Angular.eigen l / (108 * M ^ 2))
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`

### `PhyslibElectromagnetism.Curved.NullGreen.response`

Radial response to a unit impulse in t and tortoise distance.
The first radius is the source and the second the observation point.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.response (M : ℝ) (l : ℕ) (b r t : ℝ) : ℝ
```

Definition:

```lean
def response (M : ℝ) (l : ℕ) (b r t : ℝ) :=
  green (barrier M l) (phase M 1 b)
    (t - (phase M 1 r - phase M 1 b)) (t + (phase M 1 r - phase M 1 b))
```

### `PhyslibElectromagnetism.Curved.NullGreen.before_light`

No field arrives before the radial light travel time.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.before_light (M : ℝ) (l : ℕ) (b r t : ℝ)
  (ht :
    t <
      |PhyslibElectromagnetism.Curved.Interaction.phase M 1 r -
          PhyslibElectromagnetism.Curved.Interaction.phase M 1 b|) :
  PhyslibElectromagnetism.Curved.NullGreen.response M l b r t = 0
```

Hypotheses:

- `ht : t < |PhyslibElectromagnetism.Curved.Interaction.phase M 1 r - PhyslibElectromagnetism.Curved.Interaction.phase M 1 b|`

### `PhyslibElectromagnetism.Curved.NullGreen.impulse`

The weak radial equation for every positive electromagnetic
multipole on the Schwarzschild exterior.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.impulse {M b : ℝ} {l : ℕ} (hM : 0 < M) (hl : 0 < l)
  (_hb : 2 * M < b) {L N U W : ℝ} (hL : L < 0) (hN : N < 0) (hU : 0 < U) (hW : 0 < W)
  {φ φu φuv : ℝ × ℝ → ℝ} (ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv) :
  ∫ (u : ℝ) in L..U,
      ∫ (v : ℝ) in N..W,
        PhyslibElectromagnetism.Curved.NullGreen.response M l b
              (PhyslibElectromagnetism.Curved.NullGreen.areal M
                (PhyslibElectromagnetism.Curved.Interaction.phase M 1 b + (v - u) / 2))
              ((u + v) / 2) *
            (4 * φuv (u, v) +
              PhyslibElectromagnetism.Curved.NullGreen.barrier M l
                  (PhyslibElectromagnetism.Curved.Interaction.phase M 1 b + (v - u) / 2) *
                φ (u, v)) /
          2 =
    φ (0, 0)
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `_hb : 2 * M < b`
- `hL : L < 0`
- `hN : N < 0`
- `hU : 0 < U`
- `hW : 0 < W`
- `ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv`
