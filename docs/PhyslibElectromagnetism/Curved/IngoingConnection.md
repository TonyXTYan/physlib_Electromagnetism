# Ricci and Einstein tensors through the Kerr–Newman horizons

Module `PhyslibElectromagnetism.Curved.IngoingConnection`, source [`PhyslibElectromagnetism/Curved/IngoingConnection.lean`](../../../PhyslibElectromagnetism/Curved/IngoingConnection.lean).

Differentiate the connection on the entire open advanced patch. In
particular, no cancellation with a pole in Δ or continuity across a
missing point is needed to obtain the values at the horizons.

### `PhyslibElectromagnetism.Curved.Ingoing.ricci`

Ricci curvature computed from the metric in Physlib's Riemann convention.
The off-diagonal vψ and rψ components are retained.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.ricci {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).ricciComp x i j =
    PhyslibElectromagnetism.Curved.Ingoing.source M a Q x i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.scalar_zero`

The scalar curvature vanishes, including for nonzero charge and spin.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.scalar_zero {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).ricciScalar x = 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.einstein_eq_source`

Einstein tensor of the advanced metric, also valid at Δ = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.einstein_eq_source {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).einsteinComp x i j =
    PhyslibElectromagnetism.Curved.Ingoing.source M a Q x i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
