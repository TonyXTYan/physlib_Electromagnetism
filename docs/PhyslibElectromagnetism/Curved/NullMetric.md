# Exterior Schwarzschild metric in the null coordinates of the impulse

Module `PhyslibElectromagnetism.Curved.NullMetric`, source [`PhyslibElectromagnetism/Curved/NullMetric.lean`](../../../PhyslibElectromagnetism/Curved/NullMetric.lean).

Coordinates are (u,v,θ,φ) with u and v measured from the source event
at tortoise position a. In these coordinates the Schwarzschild line
element is −f du dv + r² dΩ². The volume and raised field below use the
same coordinate tensor operations as the curved Maxwell action.

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.distance`

Tortoise coordinate of the observation point.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.distance (a : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def distance (a : ℝ) (x : SpaceTime 3) := a + (x V - x U)/2
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.r`

Areal radius of the observation point.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.r (M a : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def r (M a : ℝ) (x : SpaceTime 3) := areal M (distance a x)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.f`

Schwarzschild metric function f.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.f (M a : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def f (M a : ℝ) (x : SpaceTime 3) := (schwarzschild M).metricFn (r M a x)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.other`

The two null coordinates are paired, while θ and φ are diagonal.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.other (i : PhyslibElectromagnetism.Curved.Idx) :
  Fin 1 ⊕ Fin 3
```

Definition:

```lean
def other (i : Idx) := Equiv.swap U V i
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.entry`

The single nonzero component in each row of the metric.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.entry (M a : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def entry (M a : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = P then r M a x ^ 2 else
    if i = F then r M a x ^ 2 * Real.sin (x P) ^ 2 else -f M a x / 2
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.metric`

Covariant metric in double-null coordinates.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.metric (M a : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def metric (M a : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  if other i = j then entry M a x i else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse`

Contravariant metric in the same coordinates.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse (M a : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def inverse (M a : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  if other i = j then (entry M a x i)⁻¹ else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.volume`

Oriented volume density, used where sin θ is positive.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.volume (M a : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def volume (M a : ℝ) (x : SpaceTime 3) := f M a x / 2 * r M a x ^ 2 * Real.sin (x P)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.radial_metric`

Null coordinates recover the original Schwarzschild radial quadratic
form with dt = (du+dv)/2 and dr = f (dv−du)/2.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.radial_metric {M : ℝ} (hM : 0 < M) (a : ℝ)
  (x : SpaceTime) (u v : ℝ) :
  have h := PhyslibElectromagnetism.Curved.NullGreen.Chart.f M a x;
  -h * ((u + v) / 2) ^ 2 + h⁻¹ * (h * (v - u) / 2) ^ 2 = -h * u * v
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.positive`

The areal radius and the exterior metric coefficient are positive.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.positive {M : ℝ} (hM : 0 < M) (a : ℝ)
  (x : SpaceTime) :
  0 < PhyslibElectromagnetism.Curved.NullGreen.Chart.r M a x ∧
    0 < PhyslibElectromagnetism.Curved.NullGreen.Chart.f M a x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse_eq`

The metric and inverse multiply to the identity on every
off-axis chart.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse_eq {M : ℝ} {x : SpaceTime} (hM : 0 < M)
  (a : ℝ) (hs : 0 < Real.sin (x.val 3 (Sum.inr 1))) (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      PhyslibElectromagnetism.Curved.NullGreen.Chart.metric M a x i k *
        PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse M a x k j =
    if i = j then 1 else 0
```

Hypotheses:

- `hM : 0 < M`
- `hs : 0 < Real.sin (x.val 3 (Sum.inr 1))`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.volume_eq`

The coordinate volume is the positive square root of the
negative determinant.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.volume_eq {M : ℝ} {x : SpaceTime} (hM : 0 < M)
  (a : ℝ) (hs : 0 < Real.sin (x.val 3 (Sum.inr 1))) :
  PhyslibElectromagnetism.Curved.NullGreen.Chart.volume M a x =
    √(-(Matrix.of (PhyslibElectromagnetism.Curved.NullGreen.Chart.metric M a x)).det)
```

Hypotheses:

- `hM : 0 < M`
- `hs : 0 < Real.sin (x.val 3 (Sum.inr 1))`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.raised`

Raising a two-form exchanges the null indices and divides by the
corresponding metric components.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.raised (M a : ℝ) (x : SpaceTime)
  (T : PhyslibElectromagnetism.Curved.Tensor) (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.raise
      (PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse M a x) T i j =
    (PhyslibElectromagnetism.Curved.NullGreen.Chart.entry M a x i)⁻¹ *
        (PhyslibElectromagnetism.Curved.NullGreen.Chart.entry M a x j)⁻¹ *
      T (PhyslibElectromagnetism.Curved.NullGreen.Chart.other i)
        (PhyslibElectromagnetism.Curved.NullGreen.Chart.other j)
```
