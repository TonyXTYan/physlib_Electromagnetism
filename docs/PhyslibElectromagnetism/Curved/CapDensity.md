# Maxwell flux at the rotation axis

Module `PhyslibElectromagnetism.Curved.CapDensity`, source [`PhyslibElectromagnetism/Curved/CapDensity.lean`](../../../PhyslibElectromagnetism/Curved/CapDensity.lean).

The projected area element has the magnitude 1/√Z, where Z is
height squared. Projection and the signed radial Jacobian together
determine the sign of the complementary density.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskInverse`

Inverse metric in polar disk coordinates.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskInverse (M a h : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def diskInverse (M a h : ℝ) (x : SpaceTime 3) : Tensor := entries (Matrix.of (diskMetric M a h x))⁻¹
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskVolume`

Volume element on the disk including the axis.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskVolume (M a h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def diskVolume (M a h : ℝ) (x : SpaceTime 3) :=
  Real.sqrt (-(Matrix.of (diskMetric M a h x)).det)
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_flux`

Metric flux in the cap is the dual complementary density
with a sign fixed by the choice of root.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_flux {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.flux
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskVolume M a h)
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.diskInverse M a h)
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h))
      x i j =
    have z :=
      PhyslibElectromagnetism.Curved.complement
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual M a Q h x) i j;
    if M < h then -z else z
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_divergence`

Closure of the local dual gives all four metric divergence
equations, with no coordinate exclusion at the rotation axis.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.disk_divergence {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x)
  (hc :
    PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual M a Q h) x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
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
- `hc : PhyslibElectromagnetism.Curved.closed (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.capDual M a Q h) x`
