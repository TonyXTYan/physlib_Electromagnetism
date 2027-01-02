# Closure of the dual Maxwell field in the polar disk

Module `PhyslibElectromagnetism.Curved.CapClosed`, source [`PhyslibElectromagnetism/Curved/CapClosed.lean`](../../../PhyslibElectromagnetism/Curved/CapClosed.lean).

Work directly in (V,U,X,Y) on the open disk Z = 1−X²−Y² > 0.
The only denominators in the six independent dual components are
powers of Σ, the simple-root factor and √Z. Extracting a common
denominator allows the four exterior equations to be checked even
at X = Y = 0 and at the bifurcation sphere.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap_closed`

The dual two-form satisfies the source-free equation in the whole open disk.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.cap_closed {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  PhyslibElectromagnetism.Curved.closed
    (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual M a Q h) x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`
