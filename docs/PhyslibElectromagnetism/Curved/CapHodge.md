# Lowering the dual density on both polar caps

Module `PhyslibElectromagnetism.Curved.CapHodge`, source [`PhyslibElectromagnetism/Curved/CapHodge.lean`](../../../PhyslibElectromagnetism/Curved/CapHodge.lean).

The orientation of projection contributes a minus sign. Retaining
the height factor in the dual eliminates square roots, including
at the pole itself. Only d, Σ and the squared height enter
denominators.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_lower`

On the whole disk the metric lowers the complementary density
to the physical two-form, up to the signed volume factor.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_lower {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.raise (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h x)
      (PhyslibElectromagnetism.Curved.complement
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.scaledDual M a Q h x))
      i j =
    -((h ^ 2 + a ^ 2) / (h - M) * PhyslibElectromagnetism.Curved.Kruskal.axisScale a h x) *
      PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disc M a h x
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.eCap a Q h x)
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.bCap a Q h x) i j
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`
