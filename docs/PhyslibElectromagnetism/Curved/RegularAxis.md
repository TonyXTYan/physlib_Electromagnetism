# Regular rotation axes of a Kerr–Newman bifurcation chart

Module `PhyslibElectromagnetism.Curved.RegularAxis`, source [`PhyslibElectromagnetism/Curved/RegularAxis.lean`](../../../PhyslibElectromagnetism/Curved/RegularAxis.lean).

In either hemisphere take coordinates (V,U,X,Y), with X and Y the
first two Cartesian coordinates of the unit sphere. The sign of
u = cos θ distinguishes the hemispheres. The coefficients use only
u² = 1 − X² − Y². Write β = X dY − Y dX. The angular part of the
metric is Σ dΩ² + a² (2 B − Δ − a² (1 − u²)) β² / Σ, with
dΩ² = dX² + dY² + (X dX + Y dY)²/u² and B = r² + a².
The charts include the poles of the bifurcation sphere. Use the same
gauge, signature (−,+,+,+) and units as Bifurcation.

### `PhyslibElectromagnetism.Curved.Kruskal.diskSq`

Squared distance from the centre of the projected hemisphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskSq (x : SpaceTime) : ℝ
```

Definition:

```lean
def diskSq (x : SpaceTime 3) := x X₂ ^ 2 + x Y₃ ^ 2
```

### `PhyslibElectromagnetism.Curved.Kruskal.heightSq`

The squared vertical coordinate of the sphere on either disk.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.heightSq (x : SpaceTime) : ℝ
```

Definition:

```lean
def heightSq (x : SpaceTime 3) := 1 - diskSq x
```

### `PhyslibElectromagnetism.Curved.Kruskal.axisScale`

The value of Σ in a disk chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.axisScale (a h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def axisScale (a h : ℝ) (x : SpaceTime 3) := radius h x ^ 2 + a^2 * heightSq x
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskValid`

The open hemisphere, away from a zero of Σ.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskValid (a h : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def diskValid (a h : ℝ) (x : SpaceTime 3) : Prop :=
  0 < heightSq x ∧ axisScale a h x ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.twist`

Components of β = X dY − Y dX.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.twist (X Y : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def twist (X Y : ℝ) (i : Idx) : ℝ :=
  if i = X₂ then -Y else if i = Y₃ then X else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.meridian`

Components of X dX + Y dY.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.meridian (X Y : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) :
  ℝ
```

Definition:

```lean
def meridian (X Y : ℝ) (i : Idx) : ℝ :=
  if i = X₂ then X else if i = Y₃ then Y else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskComponents`

Assemble a metric from its two radial coefficients, the two
mixed terms with β, and the two angular coefficients.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskComponents (vv vu vb ub S C Z X Y : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def diskComponents (vv vu vb ub S C Z X Y : ℝ) (i j : Idx) :=
  frame vv vu 0 0 0 S S i j +
    (if i = V₀ then vb else if i = U₁ then ub else 0) * twist X Y j +
    (if j = V₀ then vb else if j = U₁ then ub else 0) * twist X Y i +
    S * (meridian X Y i * meridian X Y j / Z) + C * twist X Y i * twist X Y j
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskMetric`

Kerr–Newman metric on either disk. No division by X² + Y²
appears in any coefficient.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskMetric (M a h : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def diskMetric (M a h : ℝ) (x : SpaceTime 3) : Tensor :=
  let d := h-M
  let z := offset x
  let r := radius h x
  let B := r^2+a^2
  let D := z*(z+2*d)
  let L := r+h
  let S := axisScale a h x
  let n := (S-z*L)/d
  let p := a*L/d
  diskComponents
    (x U₁ ^ 2 * (2*n*L - n^2 + diskSq x * p^2)/S) n
    (x U₁ * (a*((z+2*d)*n-S) + B*p)/S) (-a*x V₀)
    S (a^2*(2*B-D-a^2*diskSq x)/S) (heightSq x) (x X₂) (x Y₃)
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskGauge`

The regular gauge potential, with its angular part proportional
to β.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskGauge (M a Q h : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def diskGauge (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  (if i = V₀ then Q*x U₁*(h*radius h x - a^2*heightSq x)/((h-M)*axisScale a h x)
   else 0) + Q*radius h x*a/axisScale a h x * twist (x X₂) (x Y₃) i
```

### `PhyslibElectromagnetism.Curved.Kruskal.disk_analytic`

Both the metric and the regular potential are real analytic over
each entire open hemisphere of a simple horizon chart wherever Σ ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_analytic {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h y i j) x ∧
    AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h y i) x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.diskValid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.axis_determinant`

Exact determinant on either rotation axis, including the points
at which both Kruskal coordinates vanish.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.axis_determinant {x : SpaceTime} (M a h : ℝ)
  (hX : x.val 3 (Sum.inr 1) = 0) (hY : x.val 3 (Sum.inr 2) = 0) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h x)).det =
    -((h ^ 2 + a ^ 2) / (h - M)) ^ 2 * PhyslibElectromagnetism.Curved.Kruskal.axisScale a h x ^ 2
```

Hypotheses:

- `hX : x.val 3 (Sum.inr 1) = 0`
- `hY : x.val 3 (Sum.inr 2) = 0`

### `PhyslibElectromagnetism.Curved.Kruskal.axis_regular`

At either pole of a simple horizon with Σ ≠ 0 the two tensors are
analytic and the metric determinant is strictly negative.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.axis_regular {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (hX : x.val 3 (Sum.inr 1) = 0)
  (hY : x.val 3 (Sum.inr 2) = 0) (hs : PhyslibElectromagnetism.Curved.Kruskal.axisScale a h x ≠ 0) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h x)).det < 0 ∧
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h y i j) x ∧
        AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h y i) x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hX : x.val 3 (Sum.inr 1) = 0`
- `hY : x.val 3 (Sum.inr 2) = 0`
- `hs : PhyslibElectromagnetism.Curved.Kruskal.axisScale a h x ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.pole_regular`

In particular neither pole of the bifurcation sphere needs a
separate assumption on Σ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.pole_regular {M a Q h : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h 0)).det < 0 ∧
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskMetric M a h y i j) 0 ∧
        AnalyticAt ℝ (fun y => PhyslibElectromagnetism.Curved.Kruskal.diskGauge M a Q h y i) 0
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
