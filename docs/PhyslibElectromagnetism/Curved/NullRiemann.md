# The radial Riemann function solves the characteristic problem

Module `PhyslibElectromagnetism.Curved.NullRiemann`, source [`PhyslibElectromagnetism/Curved/NullRiemann.lean`](../../../PhyslibElectromagnetism/Curved/NullRiemann.lean).

The uniform summability estimates justify both exchanges of integral
and series. Differentiating the resulting Volterra equation twice by
the fundamental theorem of calculus recovers the wave equation.

### `PhyslibElectromagnetism.Curved.NullGreen.volterra`

The sum of the convergent series satisfies the two-dimensional
Volterra equation with characteristic datum 1.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.volterra {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a u v : ℝ) :
  PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, u, v) =
    1 +
      ∫ (s : ℝ) in 0..u,
        ∫ (t : ℝ) in 0..v,
          PhyslibElectromagnetism.Curved.NullGreen.coefficient V (a, s, t) *
            PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, s, t)
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.edges`

Both null edges carry the free value, for all source points.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.edges {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a t : ℝ) :
  PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, 0, t) = 1 ∧
    PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, t, 0) = 1
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.density`

The smooth interior interaction density.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.density (V : ℝ → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def density (V : ℝ → ℝ) (x : Point) := coefficient V x * riemann V x
```

### `PhyslibElectromagnetism.Curved.NullGreen.density_continuous`

Joint continuity of the mixed derivative.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.density_continuous {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.density V)
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.du`

First null derivative.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.du (V : ℝ → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def du (V : ℝ → ℝ) (x : Point) :=
  ∫ t in (0 : ℝ)..x.2.2, density V (x.1,x.2.1,t)
```

### `PhyslibElectromagnetism.Curved.NullGreen.dv`

Second null derivative, in the other characteristic direction.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.dv (V : ℝ → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def dv (V : ℝ → ℝ) (x : Point) :=
  ∫ s in (0 : ℝ)..x.2.1, density V (x.1,s,x.2.2)
```

### `PhyslibElectromagnetism.Curved.NullGreen.first_continuous`

Both first derivatives are continuous, including on the two null edges.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.first_continuous {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.du V) ∧
    Continuous (PhyslibElectromagnetism.Curved.NullGreen.dv V)
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.exchange`

Fubini on a compact oriented rectangle.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.exchange {f : ℝ → ℝ → ℝ}
  (hf : Continuous (Function.uncurry f)) (u v : ℝ) :
  ∫ (s : ℝ) in 0..u, ∫ (t : ℝ) in 0..v, f s t = ∫ (t : ℝ) in 0..v, ∫ (s : ℝ) in 0..u, f s t
```

Hypotheses:

- `hf : Continuous (Function.uncurry f)`

### `PhyslibElectromagnetism.Curved.NullGreen.primitive_deriv`

An oriented primitive of a continuous function differentiates at
all real endpoints.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
  HasDerivAt (fun r => ∫ (s : ℝ) in 0..r, f s) (f u) u
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibElectromagnetism.Curved.NullGreen.first`

Both first derivatives of the Riemann function.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.first {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a u v : ℝ) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, s, v))
      (PhyslibElectromagnetism.Curved.NullGreen.du V (a, u, v)) u ∧
    HasDerivAt (fun t => PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, u, t))
      (PhyslibElectromagnetism.Curved.NullGreen.dv V (a, u, v)) v
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.mixed`

The classical mixed wave equation in both derivative orders.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.mixed {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a u v : ℝ) :
  HasDerivAt (fun t => PhyslibElectromagnetism.Curved.NullGreen.du V (a, u, t))
      (PhyslibElectromagnetism.Curved.NullGreen.density V (a, u, v)) v ∧
    HasDerivAt (fun s => PhyslibElectromagnetism.Curved.NullGreen.dv V (a, s, v))
      (PhyslibElectromagnetism.Curved.NullGreen.density V (a, u, v)) u
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
