# Coordinate and gauge primitives on the overlap

Module `PhyslibElectromagnetism.Curved.AdvancedCoordinates`, source [`PhyslibElectromagnetism/Curved/AdvancedCoordinates.lean`](../../../PhyslibElectromagnetism/Curved/AdvancedCoordinates.lean).

Integrate the radial shifts on any interval avoiding the roots of Δ.
This constructs the change of coordinates and the gauge function whose
differentials occur in the tensor pullbacks. The advanced metric itself
requires no choice of primitives and remains defined at Δ = 0.

### `PhyslibElectromagnetism.Curved.Ingoing.segment`

The segment from the reference radius c to r stays in one
Boyer–Lindquist component. One may always centre the segment at r.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.segment (M a Q c r : ℝ) : Prop
```

Definition:

```lean
def segment (M a Q c r : ℝ) := ∀ s ∈ Set.uIcc c r, delta M a Q s ≠ 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.centred`

Every overlap point has an admissible choice of integration base.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.centred {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.Ingoing.segment M a Q (x.val 3 (Sum.inr 0)) (x.val 3 (Sum.inr 0))
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Ingoing.segment_near`

A single base radius works throughout a neighbourhood of any
overlap point, so the identities below hold locally as functions.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.segment_near {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  ∀ᶠ (y : SpaceTime) in nhds x,
    PhyslibElectromagnetism.Curved.Ingoing.segment M a Q (x.val 3 (Sum.inr 0)) (y.val 3 (Sum.inr 0))
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Ingoing.numerator`

Numerators of the two coordinate shifts.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.numerator (a : ℝ) (i : PhyslibElectromagnetism.Curved.Idx)
  (r : ℝ) : ℝ
```

Definition:

```lean
def numerator (a : ℝ) (i : Idx) (r : ℝ) :=
  if i = V₀ then r^2+a^2 else if i = P₃ then a else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.primitive`

An antiderivative normalised to zero at c.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.primitive (M a Q c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def primitive (M a Q c : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  ∫ s in c..r, f s / delta M a Q s
```

### `PhyslibElectromagnetism.Curved.Ingoing.translate`

Advanced time and azimuth for sign +1, and the inverse shifts for
sign −1. Radius and latitude are unchanged.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.translate (M a Q c sign : ℝ) (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def translate (M a Q c sign : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  ⟨fun i => x i + sign * primitive M a Q c (numerator a i) (x R₁)⟩
```

### `PhyslibElectromagnetism.Curved.Ingoing.fixed`

The map leaves the radial and polar arguments of the field profiles fixed.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.fixed (M a Q c sign : ℝ) (x : SpaceTime) :
  (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c sign x).val 3 (Sum.inr 0) =
      x.val 3 (Sum.inr 0) ∧
    (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c sign x).val 3 (Sum.inr 1) =
      x.val 3 (Sum.inr 1)
```

### `PhyslibElectromagnetism.Curved.Ingoing.undo`

Opposite shifts invert each other component by component.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.undo (M a Q c sign : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c (-sign)
          (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c sign x)).val
      3 i =
    x.val 3 i
```

### `PhyslibElectromagnetism.Curved.Ingoing.jacobian`

The Jacobian of the integrated shifts is the coframe used for
pulling back both tensors.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.jacobian {M a Q : ℝ} {x : SpaceTime} {c : ℝ}
  (h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0)))
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv j
      (fun z => (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 z).val 3 i) x =
    PhyslibElectromagnetism.Curved.Ingoing.coframe M a Q x i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))`

### `PhyslibElectromagnetism.Curved.Ingoing.gauge`

The difference between the two gauges is an exact one-form on
each overlap component.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.gauge {M a Q : ℝ} {x : SpaceTime} {c : ℝ}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0)))
  (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i,
      PhyslibElectromagnetism.Curved.Ingoing.coframe M a Q x i j *
        PhyslibElectromagnetism.Curved.Rotating.potential a Q
          (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 x) i =
    PhyslibElectromagnetism.Curved.Rotating.potential a Q x j +
      SpaceTime.deriv j
        (fun z =>
          PhyslibElectromagnetism.Curved.Ingoing.primitive M a Q c (fun r => -Q * r)
            (z.val 3 (Sum.inr 0)))
        x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`
- `h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))`

### `PhyslibElectromagnetism.Curved.Ingoing.metric_pullback`

Metric pullback evaluated at the transformed point, with the
Jacobian computed from the actual coordinate functions.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.metric_pullback {M a Q : ℝ} {x : SpaceTime} {c : ℝ}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (fun i j =>
        SpaceTime.deriv j
          (fun z => (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 z).val 3 i) x)
      (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q
        (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 x)) =
    PhyslibElectromagnetism.Curved.Rotating.metric M a Q x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`
- `h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))`

### `PhyslibElectromagnetism.Curved.Ingoing.field_pullback`

The Maxwell field transforms by the same Jacobian, with no
residual gauge term.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.field_pullback {M a Q : ℝ} {x : SpaceTime} {c : ℝ}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (fun i j =>
        SpaceTime.deriv j
          (fun z => (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 z).val 3 i) x)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q)
        (PhyslibElectromagnetism.Curved.Ingoing.translate M a Q c 1 x)) =
    PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`
- `h : PhyslibElectromagnetism.Curved.Ingoing.segment M a Q c (x.val 3 (Sum.inr 0))`
