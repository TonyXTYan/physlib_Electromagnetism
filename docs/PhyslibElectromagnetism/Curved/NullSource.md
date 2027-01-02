# The retarded fundamental solution of a radial wave equation

Module `PhyslibElectromagnetism.Curved.NullSource`, source [`PhyslibElectromagnetism/Curved/NullSource.lean`](../../../PhyslibElectromagnetism/Curved/NullSource.lean).

For P = ∂ₜ² − ∂ₓ² + V(x), the retarded kernel is R/2 in the causal
quadrant and zero outside. The null-coordinate volume form is
dt dx = du dv / 2. Testing against Pφ therefore gives exactly φ at
the source. We integrate over any rectangle containing the source,
with vanishing outgoing boundary data on the test function. No value
at a single point is used as a model for a Dirac source.

### `PhyslibElectromagnetism.Curved.NullGreen.green`

Retarded radial Green kernel. The source lies at (u,v) = (0,0).
The wavefront uses the interior trace convention.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.green (V : ℝ → ℝ) (a u v : ℝ) : ℝ
```

Definition:

```lean
def green (V : ℝ → ℝ) (a u v : ℝ) :=
  if 0 ≤ u ∧ 0 ≤ v then riemann V (a,u,v) / 2 else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Test`

Test data with the indicated continuous mixed partial. Upper edges
can always be taken beyond the support of a compactly supported test.

```lean
structure PhyslibElectromagnetism.Curved.NullGreen.Test (U W : ℝ) (φ φu φuv : ℝ × ℝ → ℝ) : Prop
```

Definition:

```lean
structure Test (U W : ℝ) (φ φu φuv : ℝ × ℝ → ℝ) : Prop where
  value : Continuous φ
  first : Continuous φu
  mixed : Continuous φuv
  du : ∀ u v, HasDerivAt (fun s => φ (s,v)) (φu (u,v)) u
  dv : ∀ u v, HasDerivAt (fun t => φu (u,t)) (φuv (u,v)) v
  right : ∀ v, φ (U,v) = 0
  upper : ∀ u, φu (u,W) = 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.causal`

No response before a signal can traverse the tortoise distance.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.causal (V : ℝ → ℝ) (a t x : ℝ) (h : t < |x - a|) :
  PhyslibElectromagnetism.Curved.NullGreen.green V a (t - (x - a)) (t + (x - a)) = 0
```

Hypotheses:

- `h : t < |x - a|`

### `PhyslibElectromagnetism.Curved.NullGreen.front`

Both future fronts have jump height 1/2.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.front {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
  PhyslibElectromagnetism.Curved.NullGreen.green V a 0 s = 1 / 2 ∧
    PhyslibElectromagnetism.Curved.NullGreen.green V a s 0 = 1 / 2
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hs : 0 ≤ s`

### `PhyslibElectromagnetism.Curved.NullGreen.weak`

Distributional normalisation, including the null-coordinate Jacobian.
The test may be nonzero on the incoming edges since the support of G
is restricted to the future of the source.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.weak {V : ℝ → ℝ} {C U W L N : ℝ} {φ φu φuv : ℝ × ℝ → ℝ}
  (hv : Continuous V) (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a : ℝ)
  (hl : L < 0) (hn : N < 0) (hu : 0 < U) (hw : 0 < W)
  (ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv) :
  ∫ (u : ℝ) in L..U,
      ∫ (v : ℝ) in N..W,
        PhyslibElectromagnetism.Curved.NullGreen.green V a u v *
            (4 * φuv (u, v) + V (a + (v - u) / 2) * φ (u, v)) /
          2 =
    φ (0, 0)
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hl : L < 0`
- `hn : N < 0`
- `hu : 0 < U`
- `hw : 0 < W`
- `ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv`
