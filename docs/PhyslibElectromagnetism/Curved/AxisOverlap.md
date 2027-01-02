# Pullback of the disk metric and gauge

Module `PhyslibElectromagnetism.Curved.AxisOverlap`, source [`PhyslibElectromagnetism/Curved/AxisOverlap.lean`](../../../PhyslibElectromagnetism/Curved/AxisOverlap.lean).

Use the coordinate derivative proved in AxisTransition. The identities
hold on both hemispheres for arbitrary tangent components. They are
valid right through U = V = 0 because the transition affects only the
angular coordinates.

### `PhyslibElectromagnetism.Curved.Kruskal.disk_pull_metric`

Equality of the metric on any two tangent vectors throughout the
overlap of the angular and disk coordinates, for Σ ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_pull_metric {a h : ℝ} {x : SpaceTime} (M : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x)
  (v w : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.pair
      (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h
        (PhyslibElectromagnetism.Curved.Kruskal.diskMap x))
      (PhyslibElectromagnetism.Curved.Kruskal.diskPush x v)
      (PhyslibElectromagnetism.Curved.Kruskal.diskPush x w) =
    PhyslibElectromagnetism.Curved.Charged.pair
      (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x) v w
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
- `hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_pull_gauge`

The potentials themselves agree on the overlap. No singular
change of electromagnetic gauge is used at either axis.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_pull_gauge {x : SpaceTime} (M a Q h : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (v : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.contract
      (PhyslibElectromagnetism.Curved.Kruskal.diskPush x v)
      (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h
        (PhyslibElectromagnetism.Curved.Kruskal.diskMap x)) =
    PhyslibElectromagnetism.Curved.Charged.contract v
      (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h x)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_lagrangian`

The minimally coupled particle Lagrangian from Charged is
unchanged by the transition on either punctured disk.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_lagrangian {a h : ℝ} {x : SpaceTime} (M Q q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x)
  (v : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.lagrangian q
      (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h)
      (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h)
      (PhyslibElectromagnetism.Curved.Kruskal.diskMap x)
      (PhyslibElectromagnetism.Curved.Kruskal.diskPush x v) =
    PhyslibElectromagnetism.Curved.Charged.lagrangian q
      (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h)
      (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h) x v
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
- `hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
