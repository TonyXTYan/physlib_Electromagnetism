# Electromagnetic source in advanced coordinates

Module `PhyslibElectromagnetism.Curved.IngoingStress`, source [`PhyslibElectromagnetism/Curved/IngoingStress.lean`](../../../PhyslibElectromagnetism/Curved/IngoingStress.lean).

Take A = −Qr/Σ (dv − a(1−u²)dψ), a regular gauge on both horizons.
Its exterior derivative has the same component functions as in the
Boyer–Lindquist chart. Raising both indices with the new inverse metric
gives the same density even at Δ = 0. Lower the mixed stress with the
new metric to obtain the extra radial components.

### `PhyslibElectromagnetism.Curved.Ingoing.flux_eq`

Raising the advanced two-form gives the mass-independent density.
The comparison chart at M = 0 is regular on the whole advanced domain.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.flux_eq {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x =
    PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Rotating.inverse 0 a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.maxwell`

Both vacuum Maxwell equations through the coordinate horizons.
Equality of densities on a neighbourhood justifies differentiation.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.maxwell {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
            (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Rotating.potential a Q)))
          x j =
        0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.stress_eq`

All source components from the stress tensor of dA, with no
curvature or horizon hypotheses.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.stress_eq {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  8 * Real.pi *
      PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x)
        (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
        i j =
    PhyslibElectromagnetism.Curved.Ingoing.source M a Q x i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
