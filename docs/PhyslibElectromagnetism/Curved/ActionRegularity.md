# Compact connection variations

Module `PhyslibElectromagnetism.Curved.ActionRegularity`, source [`PhyslibElectromagnetism/Curved/ActionRegularity.lean`](../../../PhyslibElectromagnetism/Curved/ActionRegularity.lean).

C² regularity of the covariant metric ensures that the Christoffel
symbols and the weighted inverse metric are C¹ on the open patch. A
compactly supported C¹ connection perturbation therefore produces a
C¹ compactly supported Palatini boundary current, even if the metric
is singular outside the patch. Integrating its divergence gives zero.

### `PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_inverse`

C² metric components suffice for the C¹ inverse used here.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_inverse
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ContDiffAt ℝ 1 (fun y => C.ginvComp y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_weighted`

On a regular patch the inverse metric density is C¹ in the chart coordinates.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_weighted
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ContDiffAt ℝ 1 (fun y => PhyslibElectromagnetism.Curved.Gravity.weighted C y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_connection`

The Levi-Civita connection is C¹ at each regular event.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.smooth_connection
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) : ContDiffAt ℝ 1 (fun y => C.christoffel y k i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Regular.continuous_ricci`

Ricci components are continuous wherever the chart metric is regular and C².

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Regular.continuous_ricci
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ContinuousAt (fun y => C.ricciComp y i j) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Patch`

Assumptions on the open chart. No regularity outside U is needed.

```lean
structure PhyslibElectromagnetism.Curved.Gravity.Patch (C : GeneralRelativity.CoordinateMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (U : Set SpaceTime) : Prop
```

Definition:

```lean
structure Patch (C : CoordinateMetric 3) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop where
  isOpen : IsOpen U
  regular : ∀ x ∈ U, Regular C x
  field : ∀ i j, ContinuousOn (fun x => F x i j) U
  skew : ∀ x ∈ U, ∀ i j, F x i j = -F x j i
```

### `PhyslibElectromagnetism.Curved.Gravity.Test`

Common compact region for the metric and connection perturbations.

```lean
structure PhyslibElectromagnetism.Curved.Gravity.Test (U K : Set SpaceTime) (u : SpaceTime → ℝ)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection) : Prop
```

Definition:

```lean
structure Test (U K : Set (SpaceTime 3)) (u : SpaceTime 3 → ℝ) (L : Connection) : Prop where
  compact : IsCompact K
  inside : K ⊆ U
  scalar : ContDiff ℝ ∞ u
  support : tsupport u ⊆ K
  perturb (a i j : Idx) : ContDiff ℝ 1 (fun y => L y a i j)
  localised (a i j : Idx) : tsupport (fun y => L y a i j) ⊆ K
```

### `PhyslibElectromagnetism.Curved.Gravity.Test.diff`

Each component of a compact C¹ connection perturbation is differentiable.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Test.diff {U K : Set SpaceTime} {u : SpaceTime → ℝ}
  {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L) (y : SpaceTime)
  (a i j : PhyslibElectromagnetism.Curved.Idx) : DifferentiableAt ℝ (fun z => L z a i j) y
```

Hypotheses:

- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`

### `PhyslibElectromagnetism.Curved.Gravity.surface_integral`

The Palatini boundary term integrates to zero for every compact
connection perturbation in the regular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.surface_integral {C : GeneralRelativity.CoordinateMetric}
  {U K : Set SpaceTime} {u : SpaceTime → ℝ} {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L) :
  ∫ (x : SpaceTime) in K, PhyslibElectromagnetism.Curved.Gravity.surface C L x = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`
