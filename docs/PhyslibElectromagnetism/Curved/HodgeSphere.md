# Electric and magnetic sectors on a static spherical metric

Module `PhyslibElectromagnetism.Curved.HodgeSphere`, source [`PhyslibElectromagnetism/Curved/HodgeSphere.lean`](../../../PhyslibElectromagnetism/Curved/HodgeSphere.lean).

Use signature (−,+,+,+), orientation (t,r,θ,φ), Gaussian fields and
G = c = 1. The density form of the Hodge star in Dual turns d⋆F into
a divergence. Here we prove the converse component reduction, the
Lorentzian identity ⋆⋆F = −F and vacuum duality in the chart. No time
separation or field equations for the background metric are required.

### `PhyslibElectromagnetism.Curved.SphericalWave.closed_iff`

The four oriented components tested by the exterior derivative
are equivalent to all ordered triples for an antisymmetric field.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.closed_iff
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i) :
  PhyslibElectromagnetism.Curved.closed F x ↔
    ∀ (j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.exterior F x j = 0
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`

### `PhyslibElectromagnetism.Curved.SphericalWave.Vacuum`

A vacuum solution at an event with skew components everywhere.
We retain differentiability of both the field and its density for
use in linear combinations.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : Prop
```

Definition:

```lean
structure Vacuum (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Prop where
  skew : ∀ y i j, F y i j = -F y j i
  diff : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x
  diffFlux : ∀ i j, DifferentiableAt ℝ
    (fun y => flux Radial.weight (ginvComp S) F y i j) x
  bianchi : closed F x
  maxwell : ∀ j, divergence (flux Radial.weight (ginvComp S) F) x j = 0
```

### `PhyslibElectromagnetism.Curved.SphericalWave.raised`

Double raising in the diagonal spherical metric.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.raised {x : SpaceTime}
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (F : PhyslibElectromagnetism.Curved.Tensor) (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.raise (GeneralRelativity.Metrics.Spherical.ginvComp S x) F i j =
    GeneralRelativity.Metrics.Spherical.ginvComp S x i i *
        GeneralRelativity.Metrics.Spherical.ginvComp S x j j *
      F i j
```

### `PhyslibElectromagnetism.Curved.SphericalWave.star`

The Hodge dual for a static spherical metric.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.star
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def star (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor) :=
  dual Radial.weight (ginvComp S) F
```

### `PhyslibElectromagnetism.Curved.SphericalWave.star_skew`

The Hodge dual is skew by construction.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.star_skew
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.SphericalWave.star S F x i j =
    -PhyslibElectromagnetism.Curved.SphericalWave.star S F x j i
```

### `PhyslibElectromagnetism.Curved.SphericalWave.flux_star`

Multiplying by the volume and raising both indices of the dual
complements the original field with the Lorentzian minus sign.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.flux_star {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
      (GeneralRelativity.Metrics.Spherical.ginvComp S)
      (PhyslibElectromagnetism.Curved.SphericalWave.star S F) x i j =
    -PhyslibElectromagnetism.Curved.complement (F x) i j
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.SphericalWave.star_star`

Applying the Lorentzian star twice negates any skew field.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.star_star
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.SphericalWave.star S
      (PhyslibElectromagnetism.Curved.SphericalWave.star S F) x i j =
    -F x i j
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.star`

Both vacuum laws and the needed regularity pass to the dual.
Regularity of the metric function is used only to stay on the chart
in a neighbourhood of the observation point.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.star
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S
    (PhyslibElectromagnetism.Curved.SphericalWave.star S F) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
