# First variation of Einstein–Hilbert gravity with a Maxwell field

Module `PhyslibElectromagnetism.Curved.EinsteinHilbert`, source [`PhyslibElectromagnetism/Curved/EinsteinHilbert.lean`](../../../PhyslibElectromagnetism/Curved/EinsteinHilbert.lean).

Use the first-order action w(R − 2Λ)/(16π) − w Fᵢⱼ Fⁱʲ/(16π), with
w = √(−det g), signature (−,+,+,+), G = c = 1 and Gaussian charge.
The inverse metric and the affine connection can vary independently.
At a Levi-Civita background we derive the curvature boundary term,
the trace reversal and the Maxwell source, without assuming field equations.
The scalar calculation also applies to induced changes of connection
along metric paths whenever the indicated derivatives commute.

### `PhyslibElectromagnetism.Curved.Gravity.pair`

Componentwise contraction of two arrays with opposite variance.

```lean
def PhyslibElectromagnetism.Curved.Gravity.pair (D R : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def pair (D R : Tensor) := ∑ i, ∑ j, D i j * R i j
```

### `PhyslibElectromagnetism.Curved.Gravity.einsteinHilbert`

Einstein–Hilbert density before dividing by 16π. The two array
arguments are the inverse metric and the Ricci tensor.

```lean
def PhyslibElectromagnetism.Curved.Gravity.einsteinHilbert (Λ : ℝ)
  (B R : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def einsteinHilbert (Λ : ℝ) (B R : Tensor) :=
  measureFactor B * (pair B R - 2 * Λ)
```

### `PhyslibElectromagnetism.Curved.Gravity.coupled`

Add the Maxwell density, holding the electromagnetic two-form fixed.

```lean
def PhyslibElectromagnetism.Curved.Gravity.coupled (Λ : ℝ)
  (B R F : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def coupled (Λ : ℝ) (B R F : Tensor) :=
  einsteinHilbert Λ B R / (16 * Real.pi) + lagrangian (measureFactor B) B F 0
```

### `PhyslibElectromagnetism.Curved.Gravity.geometry`

The geometric tensor G + Λg.

```lean
def PhyslibElectromagnetism.Curved.Gravity.geometry (C : GeneralRelativity.CoordinateMetric) (Λ : ℝ)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def geometry (C : CoordinateMetric 3) (Λ : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  C.einsteinComp x i j + Λ * C.gComp x i j
```

### `PhyslibElectromagnetism.Curved.Gravity.residual`

Difference between the geometric tensor and 8π times the Gaussian
Maxwell stress.

```lean
def PhyslibElectromagnetism.Curved.Gravity.residual (C : GeneralRelativity.CoordinateMetric) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def residual (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) :=
  geometry C Λ x i j - 8 * Real.pi * stress (C.gComp x) (C.ginvComp x) (F x) i j
```

### `PhyslibElectromagnetism.Curved.Gravity.surface`

Unintegrated divergence in the connection variation.

```lean
def PhyslibElectromagnetism.Curved.Gravity.surface (C : GeneralRelativity.CoordinateMetric)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection) (x : SpaceTime) : ℝ
```

Definition:

```lean
def surface (C : CoordinateMetric 3) (L : Connection) (x : SpaceTime 3) :=
  ∑ k, ∂_ k (boundary C L k) x
```

### `PhyslibElectromagnetism.Curved.Gravity.scalar_variation`

Both contributions to the variation of the Ricci scalar, including
the derivative of the connection inside Ricci.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.scalar_variation {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {B R : ℝ → PhyslibElectromagnetism.Curved.Tensor} {D : PhyslibElectromagnetism.Curved.Tensor}
  (hd : HasDerivAt B D 0)
  (hr :
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      HasDerivAt (fun s => R s i j)
        (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j) 0) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Gravity.pair (B s) (R s))
    (PhyslibElectromagnetism.Curved.Gravity.pair D (R 0) +
      PhyslibElectromagnetism.Curved.Gravity.pair (B 0)
        (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x))
    0
```

Hypotheses:

- `hd : HasDerivAt B D 0`
- `hr : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => R s i j) (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j) 0`

### `PhyslibElectromagnetism.Curved.Gravity.density_variation`

First variation for any inverse-metric direction D and connection
perturbation L at the specified event. The derivative of the Ricci
path can be supplied by `ricci_derivative` or `ricci_linear`.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.density_variation {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {B R : ℝ → PhyslibElectromagnetism.Curved.Tensor} {D : PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) (Λ : ℝ) (hb : B 0 = C.ginvComp x)
  (hd : HasDerivAt B D 0) (h₀ : R 0 = C.ricciComp x)
  (hr :
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      HasDerivAt (fun s => R s i j)
        (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j) 0)
  (hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Gravity.einsteinHilbert Λ (B s) (R s))
    (PhyslibElectromagnetism.Curved.Gravity.weight C x *
        PhyslibElectromagnetism.Curved.Gravity.pair D
          (PhyslibElectromagnetism.Curved.Gravity.geometry C Λ x) +
      PhyslibElectromagnetism.Curved.Gravity.surface C L x)
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hb : B 0 = C.ginvComp x`
- `hd : HasDerivAt B D 0`
- `h₀ : R 0 = C.ricciComp x`
- `hr : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => R s i j) (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j) 0`
- `hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x`

### `PhyslibElectromagnetism.Curved.Gravity.metricPath`

Rank-one metric test with arbitrary real multiplier. Such tests
span the symmetric inverse-metric directions.

```lean
def PhyslibElectromagnetism.Curved.Gravity.metricPath (B : PhyslibElectromagnetism.Curved.Tensor)
  (v : PhyslibElectromagnetism.Curved.Form) (u s : ℝ) : PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def metricPath (B : Tensor) (v : Form) (u s : ℝ) : Tensor :=
  fun i j => B i j + (s * u) * (v i * v j)
```

### `PhyslibElectromagnetism.Curved.Gravity.coupled_variation`

The metric and connection terms of the coupled action at a single
event. Both variations occur on the same path.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.coupled_variation {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i)
  (v : PhyslibElectromagnetism.Curved.Form) (u : ℝ)
  (hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x) :
  HasDerivAt
    (fun s =>
      PhyslibElectromagnetism.Curved.Gravity.coupled Λ
        (PhyslibElectromagnetism.Curved.Gravity.metricPath (C.ginvComp x) v u s)
        (PhyslibElectromagnetism.Curved.Gravity.ricci (C.christoffel + s • L) x) (F x))
    ((u * PhyslibElectromagnetism.Curved.Gravity.weight C x *
          PhyslibElectromagnetism.Curved.quadratic v
            (PhyslibElectromagnetism.Curved.Gravity.residual C Λ F x) +
        PhyslibElectromagnetism.Curved.Gravity.surface C L x) /
      (16 * Real.pi))
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
- `hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x`
