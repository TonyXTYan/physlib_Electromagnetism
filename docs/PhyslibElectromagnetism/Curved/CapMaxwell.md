# Vacuum Maxwell equations on the whole bifurcation sphere

Module `PhyslibElectromagnetism.Curved.CapMaxwell`, source [`PhyslibElectromagnetism/Curved/CapMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/CapMaxwell.lean).

The cap chart is valid on either open hemisphere. This covers
the rotation axis, including the two poles of the bifurcation
sphere where both radial coordinates vanish. The latitude
chart covers the equator and both overlaps.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_maxwell`

Both vacuum Maxwell laws with the positive volume factor and
inverse metric of the regular disk chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_maxwell {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux
            (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskVolume M a h)
            (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskInverse M a h)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h)))
          x j =
        0
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.pole`

At the centre of either polar chart, the radial electric
component on the bifurcation sphere has a finite closed form.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.pole {M a Q h : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h) 0
      (Sum.inl 0) (Sum.inr 0) =
    -Q * (h ^ 2 - a ^ 2) / ((h - M) * (h ^ 2 + a ^ 2))
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
