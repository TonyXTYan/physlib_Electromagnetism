# Faraday tensor on the overlaps of a bifurcation chart

Module `PhyslibElectromagnetism.Curved.FieldMatching`, source [`PhyslibElectromagnetism/Curved/FieldMatching.lean`](../../../PhyslibElectromagnetism/Curved/FieldMatching.lean).

Use the actual Jacobians of the advanced and disk transitions. This
compares the differentiated fields independently of the choice of
gauge, on both signed halves and both hemispheres.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.advanced_field`

The curl of the smooth potential in signed coordinates is the
pullback of the ingoing Faraday field everywhere on the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.advanced_field {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (fun i j =>
        SpaceTime.deriv j
          (fun z => (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h z).val 3 i) x)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q)
        (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x)) =
    PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h)
      x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_field`

The polar and latitude fields agree on every common point.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_field {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x)
  (ho : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (fun i j => PhyslibElectromagnetism.Curved.Kruskal.diskJacobian x i j)
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h)
        (PhyslibElectromagnetism.Curved.Kruskal.diskMap x)) =
    PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h)
      x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
- `ho : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
