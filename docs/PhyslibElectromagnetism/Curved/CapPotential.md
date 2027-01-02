# Curl of the regular electric potential on the polar disks

Module `PhyslibElectromagnetism.Curved.CapPotential`, source [`PhyslibElectromagnetism/Curved/CapPotential.lean`](../../../PhyslibElectromagnetism/Curved/CapPotential.lean).

The twist X dY − Y dX has two nonzero components. Differentiating
both, including the derivatives of the coordinate factors, recovers
the axial flux even at the centre X = Y = 0. The only denominators
used here are Σ and the simple-horizon factor h − M.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap_curl`

The disk potential gives the electric and magnetic cap profiles
throughout the regular polar patch of either simple horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap_curl {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h)
      x =
    PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disc M a h x
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.eCap a Q h x)
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.bCap a Q h x)
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`
