# Both Maxwell laws through the bifurcation surface

Module `PhyslibElectromagnetism.Curved.HorizonMaxwell`, source [`PhyslibElectromagnetism/Curved/HorizonMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/HorizonMaxwell.lean).

Use the inverse and the positive volume density of the extended
metric itself. The inner and outer horizon charts have opposite
Jacobian signs, constant throughout each chart, including the
intersection U = V = 0.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.volume`

Positive metric volume factor.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.volume (M a h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def volume (M a h : ℝ) (x : SpaceTime 3) :=
  Real.sqrt (-(Matrix.of (bridge M a h x)).det)
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.local_flux`

With either Jacobian sign the true metric flux is the
complementary density of the local magnetic field up to sign.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.local_flux {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.flux
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.volume M a h)
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.inverse M a h)
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h))
      x i j =
    have z :=
      PhyslibElectromagnetism.Curved.complement
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magneticGauge M a Q h) x)
        i j;
    if M < h then z else -z
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.maxwell`

Maxwell's equations with zero four-current at every regular
latitude point of a simple horizon chart, including U = V = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.maxwell {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux
            (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.volume M a h)
            (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.inverse M a h)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h)))
          x j =
        0
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
