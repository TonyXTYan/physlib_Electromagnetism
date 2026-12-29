# Varying the Levi-Civita connection along a metric family

Module `PhyslibElectromagnetism.Curved.MetricFamily`, source [`PhyslibElectromagnetism/Curved/MetricFamily.lean`](../../../PhyslibElectromagnetism/Curved/MetricFamily.lean).

For a metric path C(s) the connection is no longer independent. Work
with the actual Christoffel symbols of each metric. Joint C² regularity
of these functions in (s,x) suffices to commute parameter and chart
derivatives. This supplies the Ricci derivative required by the
Einstein–Hilbert variation, including the boundary term.

### `PhyslibElectromagnetism.Curved.Gravity.induced`

The induced change of the connection, computed from the actual
Levi-Civita connection along the family.

```lean
def PhyslibElectromagnetism.Curved.Gravity.induced (C : ℝ → GeneralRelativity.CoordinateMetric) :
  PhyslibElectromagnetism.Curved.Gravity.Connection
```

Definition:

```lean
def induced (C : ℝ → CoordinateMetric 3) : Connection := fun x k i j =>
  fderiv ℝ (fun p : ℝ × SpaceTime 3 => (C p.1).christoffel p.2 k i j) (0,x) (1,0)
```

### `PhyslibElectromagnetism.Curved.Gravity.SmoothConnection`

Local regularity of the Christoffel symbols as functions of the
parameter and the chart point together.

```lean
def PhyslibElectromagnetism.Curved.Gravity.SmoothConnection (C : ℝ → GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) : Prop
```

Definition:

```lean
def SmoothConnection (C : ℝ → CoordinateMetric 3) (x : SpaceTime 3) : Prop :=
  ∀ k i j, ContDiffAt ℝ 2 (fun p : ℝ × SpaceTime 3 => (C p.1).christoffel p.2 k i j) (0,x)
```

### `PhyslibElectromagnetism.Curved.Gravity.smoothConnection_of_metric`

Jointly C³ metric components and a jointly C² inverse suffice.
The connection need not be given separately.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.smoothConnection_of_metric {x : SpaceTime}
  {C : ℝ → GeneralRelativity.CoordinateMetric}
  (hg : ∀ (i j : Fin 1 ⊕ Fin 3), ContDiffAt ℝ 3 (fun p => (C p.1).gComp p.2 i j) (0, x))
  (hi : ∀ (i j : Fin 1 ⊕ Fin 3), ContDiffAt ℝ 2 (fun p => (C p.1).ginvComp p.2 i j) (0, x)) :
  PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x
```

Hypotheses:

- `hg : ∀ (i j : Fin 1 ⊕ Fin 3), ContDiffAt ℝ 3 (fun p => (C p.1).gComp p.2 i j) (0, x)`
- `hi : ∀ (i j : Fin 1 ⊕ Fin 3), ContDiffAt ℝ 2 (fun p => (C p.1).ginvComp p.2 i j) (0, x)`

### `PhyslibElectromagnetism.Curved.Gravity.SmoothConnection.differentiable`

Joint C² regularity gives differentiability of the induced connection change in the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.SmoothConnection.differentiable {x : SpaceTime}
  {C : ℝ → GeneralRelativity.CoordinateMetric}
  (h : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  DifferentiableAt ℝ (fun y => PhyslibElectromagnetism.Curved.Gravity.induced C y k i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x`

### `PhyslibElectromagnetism.Curved.Gravity.SmoothConnection.ricci_deriv`

Derivative of Physlib's metric Ricci tensor along an actual family
of metrics. No independent connection perturbation is supplied.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.SmoothConnection.ricci_deriv {x : SpaceTime}
  {C : ℝ → GeneralRelativity.CoordinateMetric}
  (h : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun t => (C t).ricciComp x i j)
    (PhyslibElectromagnetism.Curved.Gravity.deltaRicci (C 0).christoffel
      (PhyslibElectromagnetism.Curved.Gravity.induced C) x i j)
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x`

### `PhyslibElectromagnetism.Curved.Gravity.metric_variation`

The Einstein–Hilbert density differentiated along the metric path C.
The second term contains all derivatives of the induced connection.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.metric_variation {x : SpaceTime}
  {C : ℝ → GeneralRelativity.CoordinateMetric}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular (C 0) x)
  (hc : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x) (Λ : ℝ)
  {D : PhyslibElectromagnetism.Curved.Tensor} (hd : HasDerivAt (fun t => (C t).ginvComp x) D 0) :
  HasDerivAt
    (fun t =>
      PhyslibElectromagnetism.Curved.Gravity.einsteinHilbert Λ ((C t).ginvComp x)
        ((C t).ricciComp x))
    (PhyslibElectromagnetism.Curved.Gravity.weight (C 0) x *
        PhyslibElectromagnetism.Curved.Gravity.pair D
          (PhyslibElectromagnetism.Curved.Gravity.geometry (C 0) Λ x) +
      PhyslibElectromagnetism.Curved.Gravity.surface (C 0)
        (PhyslibElectromagnetism.Curved.Gravity.induced C) x)
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular (C 0) x`
- `hc : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x`
- `hd : HasDerivAt (fun t => (C t).ginvComp x) D 0`
