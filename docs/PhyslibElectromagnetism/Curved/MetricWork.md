# Coordinate work of the metric from variation

Module `PhyslibElectromagnetism.Curved.MetricWork`, source [`PhyslibElectromagnetism/Curved/MetricWork.lean`](../../../PhyslibElectromagnetism/Curved/MetricWork.lean).

Use the (−,+,+,+) coordinate convention, Gaussian charge and G = c = 1.
The metric may depend on all four coordinates. We polarise the rank-one
metric tests in `hilbert_stress` and evaluate them on the derivative of
the inverse metric. This turns the coordinate term in the Maxwell balance
into the contraction −√(−g) Tₐᵦ ∂ⱼgᵃᵇ / 2 with the same stress tensor as
in the Einstein equation. The mixed field density used in `Balance`
contains an additional 4π.

### `PhyslibElectromagnetism.Curved.Gravity.fieldAction`

Source-free Lagrangian as a function of the inverse metric with the
two-form held fixed.

```lean
def PhyslibElectromagnetism.Curved.Gravity.fieldAction (F B : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def fieldAction (F B : Tensor) : ℝ := lagrangian (measureFactor B) B F 0
```

### `PhyslibElectromagnetism.Curved.Gravity.action_diff`

Differentiability of the metric-dependent action density at any inverse
metric with negative determinant, with the field components held fixed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.action_diff {B : PhyslibElectromagnetism.Curved.Tensor}
  (h : (Matrix.of B).det < 0) (F : PhyslibElectromagnetism.Curved.Tensor) :
  DifferentiableAt ℝ (PhyslibElectromagnetism.Curved.Gravity.fieldAction F) B
```

Hypotheses:

- `h : (Matrix.of B).det < 0`

### `PhyslibElectromagnetism.Curved.Gravity.hilbert_direction`

The derivative of the field Lagrangian in every symmetric inverse
metric direction, by polarisation of the rank-one tests.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.hilbert_direction
  {B F : PhyslibElectromagnetism.Curved.Tensor} (h : (Matrix.of B).det < 0)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (D : PhyslibElectromagnetism.Curved.Tensor)
  (hd : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), D i j = D j i) :
  (fderiv ℝ (PhyslibElectromagnetism.Curved.Gravity.fieldAction F) B) D =
    -PhyslibElectromagnetism.Curved.measureFactor B / 2 *
      ∑ i,
        ∑ j,
          D i j *
            PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.covariant B) B F i
              j
```

Hypotheses:

- `h : (Matrix.of B).det < 0`
- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hd : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), D i j = D j i`

### `PhyslibElectromagnetism.Curved.Gravity.work`

The metric work per unit invariant volume, for a covariant stress T.
In a cyclic coordinate this component is zero.

```lean
def PhyslibElectromagnetism.Curved.Gravity.work (C : GeneralRelativity.CoordinateMetric) (x : SpaceTime)
  (T : PhyslibElectromagnetism.Curved.Tensor) (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def work (C : CoordinateMetric 3) (x : SpaceTime 3) (T : Tensor) (j : Idx) : ℝ :=
  -(∑ a, ∑ b, ∂_ j (fun y => C.ginvComp y a b) x * T a b) / 2
```

### `PhyslibElectromagnetism.Curved.Gravity.volume_work`

Metric work on an isotropic unit pressure equals the logarithmic
derivative of the coordinate volume.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.volume_work {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.weight C x *
      PhyslibElectromagnetism.Curved.Gravity.work C x (C.gComp x) j =
    SpaceTime.deriv j (PhyslibElectromagnetism.Curved.Gravity.weight C) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.work_frozen`

Differentiate the local action along the coordinate-dependent metric.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.work_frozen {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (F : PhyslibElectromagnetism.Curved.Tensor)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv j (fun y => PhyslibElectromagnetism.Curved.Gravity.fieldAction F (C.ginvComp y))
      x =
    PhyslibElectromagnetism.Curved.Gravity.weight C x *
      PhyslibElectromagnetism.Curved.Gravity.work C x
        (PhyslibElectromagnetism.Curved.stress (C.gComp x) (C.ginvComp x) F) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`

### `PhyslibElectromagnetism.Curved.Gravity.metric_work`

In any regular metric, including time-dependent and non-diagonal
metrics, all field-gradient terms cancel out of the geometric work.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.metric_work {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (hs : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), F x a b = -F x b a)
  (df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.geometryWork
      (PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Gravity.weight C)
        C.ginvComp F)
      F x j =
    4 * Real.pi * PhyslibElectromagnetism.Curved.Gravity.weight C x *
      PhyslibElectromagnetism.Curved.Gravity.work C x
        (PhyslibElectromagnetism.Curved.stress (C.gComp x) (C.ginvComp x) (F x)) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hs : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), F x a b = -F x b a`
- `df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x`
