# Agreement of the two extremal regular gauges

Module `PhyslibElectromagnetism.Curved.ExtremeOverlap`, source [`PhyslibElectromagnetism/Curved/ExtremeOverlap.lean`](../../../PhyslibElectromagnetism/Curved/ExtremeOverlap.lean).

The second time coordinate is the negative retarded time. Reversing
both cyclic coordinates turns the retarded metric into the advanced
one with negative electromagnetic charge parameter. The two charts
therefore inherit the existing Einstein–Maxwell theorem separately.
Here we check that they represent the same metric and field.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.jacobian`

The extremal overlap matrix is the derivative of reflect.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.jacobian {M a Q : ℝ} {x : SpaceTime}
  (he : M ^ 2 = a ^ 2 + Q ^ 2) (hn : x.val 3 (Sum.inr 0) ≠ M)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv j
      (fun z => (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a z).val 3 i) x =
    PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac M a Q (x.val 3 (Sum.inr 0)) i j
```

Hypotheses:

- `he : M ^ 2 = a ^ 2 + Q ^ 2`
- `hn : x.val 3 (Sum.inr 0) ≠ M`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.domain`

Both advanced charts have the same regular domain on the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.domain {a : ℝ} {x : SpaceTime} (M : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Ingoing.regular a
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a x)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.metric`

Tensor compatibility on both connected components away from M.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.metric {M a Q : ℝ} {x : SpaceTime}
  (he : M ^ 2 = a ^ 2 + Q ^ 2) (hn : x.val 3 (Sum.inr 0) ≠ M)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac M a Q (x.val 3 (Sum.inr 0)))
      (PhyslibElectromagnetism.Curved.Ingoing.metric M a (-Q)
        (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a x)) =
    PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x
```

Hypotheses:

- `he : M ^ 2 = a ^ 2 + Q ^ 2`
- `hn : x.val 3 (Sum.inr 0) ≠ M`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.gauge`

Exact gauge difference across the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.gauge {M a Q : ℝ} {x : SpaceTime}
  (he : M ^ 2 = a ^ 2 + Q ^ 2) (hn : x.val 3 (Sum.inr 0) ≠ M)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i,
      PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac M a Q (x.val 3 (Sum.inr 0)) i j *
        PhyslibElectromagnetism.Curved.Rotating.potential a (-Q)
          (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a x) i =
    PhyslibElectromagnetism.Curved.Rotating.potential a Q x j +
      SpaceTime.deriv j
        (fun z =>
          PhyslibElectromagnetism.Curved.Kruskal.Extremal.starGauge M Q (z.val 3 (Sum.inr 0)))
        x
```

Hypotheses:

- `he : M ^ 2 = a ^ 2 + Q ^ 2`
- `hn : x.val 3 (Sum.inr 0) ≠ M`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.faraday`

Direct two-form agreement.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.faraday {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac M a Q (x.val 3 (Sum.inr 0)))
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Rotating.potential a (-Q))
        (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a x)) =
    PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
