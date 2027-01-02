# Variation and compatibility of the metric density

Module `PhyslibElectromagnetism.Curved.MetricDensity`, source [`PhyslibElectromagnetism/Curved/MetricDensity.lean`](../../../PhyslibElectromagnetism/Curved/MetricDensity.lean).

In a four-dimensional chart of signature (−,+,+,+), with G = c = 1,
B denotes the inverse metric and w = 1/√(−det B). Compute the full
differential of w by testing individual matrix entries, then combine
it with Physlib's metric compatibility to differentiate w B. This is
the step needed to extract a boundary term from the variation of Ricci.

### `PhyslibElectromagnetism.Curved.Gravity.volume_diff`

Differentiability of the volume as a function of all sixteen
components, including directions outside the symmetric subspace.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.volume_diff {B : PhyslibElectromagnetism.Curved.Tensor}
  (h : (Matrix.of B).det < 0) : DifferentiableAt ℝ PhyslibElectromagnetism.Curved.measureFactor B
```

Hypotheses:

- `h : (Matrix.of B).det < 0`

### `PhyslibElectromagnetism.Curved.Gravity.volume_variation`

Jacobi's variation formula for the metric volume. No diagonal
form or rank restriction on the perturbation is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.volume_variation {B : PhyslibElectromagnetism.Curved.Tensor}
  (h : (Matrix.of B).det < 0) (D : PhyslibElectromagnetism.Curved.Tensor) :
  (fderiv ℝ PhyslibElectromagnetism.Curved.measureFactor B) D =
    -PhyslibElectromagnetism.Curved.measureFactor B / 2 *
      ∑ i, ∑ j, D i j * PhyslibElectromagnetism.Curved.covariant B j i
```

Hypotheses:

- `h : (Matrix.of B).det < 0`

### `PhyslibElectromagnetism.Curved.Gravity.Regular`

Regularity at a single event. Every chart derivative used below
depends only on the metric in the given neighbourhood.

```lean
structure PhyslibElectromagnetism.Curved.Gravity.Regular (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) : Prop
```

Definition:

```lean
structure Regular (C : CoordinateMetric 3) (x : SpaceTime 3) : Prop where
  interior : C.domain ∈ 𝓝 x
  smooth (i j : Idx) : ContDiffAt ℝ 2 (fun y => C.gComp y i j) x
  negative : (Matrix.of (C.ginvComp x)).det < 0
```

### `PhyslibElectromagnetism.Curved.Gravity.weight`

Coordinate volume density.

```lean
def PhyslibElectromagnetism.Curved.Gravity.weight (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def weight (C : CoordinateMetric 3) (x : SpaceTime 3) := measureFactor (C.ginvComp x)
```

### `PhyslibElectromagnetism.Curved.Gravity.weighted`

Inverse metric multiplied by the volume density.

```lean
def PhyslibElectromagnetism.Curved.Gravity.weighted (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def weighted (C : CoordinateMetric 3) (x : SpaceTime 3) (i j : Idx) :=
  weight C x * C.ginvComp x i j
```

### `PhyslibElectromagnetism.Curved.Gravity.Regular.mem`

A regular event belongs to the coordinate domain.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.mem {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) : x ∈ C.domain 3
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.positive`

The volume density is strictly positive at a regular event.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.positive {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) :
  0 < PhyslibElectromagnetism.Curved.Gravity.weight C x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.inverse`

Inverting the contravariant component matrix recovers the covariant metric.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.inverse {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) :
  PhyslibElectromagnetism.Curved.covariant (C.ginvComp x) = C.gComp x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.diff_g`

Each covariant metric component is differentiable at a regular event.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.diff_g {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) : DifferentiableAt ℝ (fun y => C.gComp y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.diff_inv`

Each inverse metric component is differentiable at a regular event.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.diff_inv {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) : DifferentiableAt ℝ (fun y => C.ginvComp y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.diff_tensor`

The entire inverse metric array is differentiable as a single map.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.diff_tensor {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) :
  DifferentiableAt ℝ C.ginvComp x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.diff_weight`

The negative determinant condition ensures differentiability of the volume density.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.diff_weight {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) :
  DifferentiableAt ℝ (PhyslibElectromagnetism.Curved.Gravity.weight C) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.diff_weighted`

Each component of the densitised inverse metric is differentiable.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.diff_weighted
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  DifferentiableAt ℝ (fun y => PhyslibElectromagnetism.Curved.Gravity.weighted C y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.inverse_compatibility`

Metric compatibility with both indices raised.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.inverse_compatibility
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv k (fun y => C.ginvComp y i j) x =
    -(∑ a, C.ginvComp x i a * C.christoffel x j k a + ∑ a, C.ginvComp x a j * C.christoffel x i k a)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.weight_deriv`

The derivative of the volume density equals the trace of the
Levi-Civita connection times the density.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.weight_deriv {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (k : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv k (PhyslibElectromagnetism.Curved.Gravity.weight C) x =
    PhyslibElectromagnetism.Curved.Gravity.weight C x * ∑ a, C.christoffel x a k a
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.weighted_deriv`

Compatibility law for the densitised inverse metric, including
the extra positive connection trace of a density of weight one.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.weighted_deriv
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv k (fun y => PhyslibElectromagnetism.Curved.Gravity.weighted C y i j) x =
    ∑ a,
      (PhyslibElectromagnetism.Curved.Gravity.weighted C x i j * C.christoffel x a k a -
          PhyslibElectromagnetism.Curved.Gravity.weighted C x i a * C.christoffel x j k a -
        PhyslibElectromagnetism.Curved.Gravity.weighted C x a j * C.christoffel x i k a)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
