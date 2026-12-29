# Analytic transition and determinant on the hemisphere disks

Module `PhyslibElectromagnetism.Curved.AxisDeterminant`, source [`PhyslibElectromagnetism/Curved/AxisDeterminant.lean`](../../../PhyslibElectromagnetism/Curved/AxisDeterminant.lean).

The disk Jacobian has determinant −u. This explains the factor 1/u²
in the metric determinant. At the pole use the central value directly.

### `PhyslibElectromagnetism.Curved.Kruskal.diskMap_analytic`

The forward transition is analytic throughout the angular
overlap. There is no choice of an azimuthal cut in this direction.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.diskMap_analytic {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) (i : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun z => (PhyslibElectromagnetism.Curved.Kruskal.diskMap z).val 3 i) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.axisBasis`

Unit coordinate vector for the angular chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.axisBasis (j i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def axisBasis (j : Idx) (i : Idx) : ℝ := if i = j then 1 else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskJacobian`

The Jacobian has the images of the original coordinate vectors
as columns.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskJacobian (x : SpaceTime) :
  Matrix PhyslibElectromagnetism.Curved.Idx PhyslibElectromagnetism.Curved.Idx ℝ
```

Definition:

```lean
def diskJacobian (x : SpaceTime 3) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => diskPush x (axisBasis j) i
```

### `PhyslibElectromagnetism.Curved.Kruskal.disk_jacobian_det`

The sign change between hemispheres is the orientation change
of orthogonal projection. The Jacobian never vanishes on the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_jacobian_det {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) :
  (PhyslibElectromagnetism.Curved.Kruskal.diskJacobian x).det = -x.val 3 (Sum.inr 1)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_metric_matrix`

Matrix form of the metric pullback.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_metric_matrix {a h : ℝ} {x : SpaceTime} (M : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x) =
    (PhyslibElectromagnetism.Curved.Kruskal.diskJacobian x).transpose *
        Matrix.of
          (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h
            (PhyslibElectromagnetism.Curved.Kruskal.diskMap x)) *
      PhyslibElectromagnetism.Curved.Kruskal.diskJacobian x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
- `hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_determinant`

Determinant everywhere on either disk, including the centre.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_determinant {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h x)).det =
    -((h ^ 2 + a ^ 2) / (h - M)) ^ 2 * PhyslibElectromagnetism.Curved.Kruskal.axisScale a h x ^ 2 /
      PhyslibElectromagnetism.Curved.Kruskal.heightSq x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_regular`

Metric nondegeneracy and analytic regularity for an arbitrary
point of a simple horizon disk with Σ ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_regular {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h x)).det < 0 ∧
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h y i j) x ∧
        AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h y i) x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_faraday`

The electromagnetic two-form itself extends analytically and
satisfies the homogeneous Maxwell equation throughout the disks.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_faraday {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h))
      x ∧
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      AnalyticAt ℝ
        (fun y =>
          PhyslibElectromagnetism.Curved.field
            (PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h) y i j)
        x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`
