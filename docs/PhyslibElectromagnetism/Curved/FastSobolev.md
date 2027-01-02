# A lifespan controlled by uniformly local Sobolev norms

Module `PhyslibElectromagnetism.Curved.FastSobolev`, source [`PhyslibElectromagnetism/Curved/FastSobolev.lean`](../../../PhyslibElectromagnetism/Curved/FastSobolev.lean).

In the simple-wave sector use the characteristic speed as the scalar
coordinate. Genuine nonlinearity ensures it is a local coordinate at
every state of finite rapidity. On the whole line a uniform bound on
the H² integrals on unit intervals controls the characteristic
Jacobian. The functions in these estimates are classical C² profiles.

### `PhyslibElectromagnetism.Curved.Fast.h2`

Classical H² norm squared on [a,b], with a ≤ b.

```lean
def PhyslibElectromagnetism.Curved.Fast.h2 (V : ℝ → ℝ) (a b : ℝ) : ℝ
```

Definition:

```lean
def h2 (V : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in a..b, V x ^ 2 + _root_.deriv V x ^ 2 + _root_.deriv (_root_.deriv V) x ^ 2
```

### `PhyslibElectromagnetism.Curved.Fast.LocalH2`

Uniformly local H² bound on all unit intervals.

```lean
def PhyslibElectromagnetism.Curved.Fast.LocalH2 (V : ℝ → ℝ) (K : ℝ) : Prop
```

Definition:

```lean
def LocalH2 (V : ℝ → ℝ) (K : ℝ) := ∀ a, 2 * h2 V a (a+1) ≤ K ^ 2
```

### `PhyslibElectromagnetism.Curved.Fast.LocalH2.gradient`

One-dimensional Sobolev embedding on a unit interval, applied to
the first derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.LocalH2.gradient {V : ℝ → ℝ} {K : ℝ}
  (hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K) (hk : 0 ≤ K) (hv : ContDiff ℝ 2 V)
  (ξ : ℝ) : |deriv V ξ| ≤ K
```

Hypotheses:

- `hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K`
- `hk : 0 ≤ K`
- `hv : ContDiff ℝ 2 V`

### `PhyslibElectromagnetism.Curved.Fast.LocalH2.regular`

The uniformly local H² size alone gives a regular characteristic
strip around time zero.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.LocalH2.regular {V : ℝ → ℝ} {K t : ℝ}
  (hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K) (hk : 0 ≤ K) (hv : ContDiff ℝ 2 V)
  (ht : t ∈ PhyslibElectromagnetism.Curved.Fast.Data.strip K) :
  PhyslibElectromagnetism.Curved.Fast.Regular V t (1 - |t| * K)
```

Hypotheses:

- `hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K`
- `hk : 0 ≤ K`
- `hv : ContDiff ℝ 2 V`
- `ht : t ∈ PhyslibElectromagnetism.Curved.Fast.Data.strip K`

### `PhyslibElectromagnetism.Curved.Fast.Data.smooth`

The initial characteristic speed inherits two continuous derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.smooth (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (h : ContDiff ℝ 2 D.R) : ContDiff ℝ 2 D.V
```

Hypotheses:

- `h : ContDiff ℝ 2 D.R`

### `PhyslibElectromagnetism.Curved.Fast.Data.sobolev`

Classical existence on a common uniformly local H² lifespan for
simple waves in the genuinely nonlinear characteristic coordinate.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.sobolev {K : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ContDiff ℝ 2 D.R) (hk : 0 ≤ K) (hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 D.V K) :
  PhyslibElectromagnetism.Curved.Fast.Classical L (PhyslibElectromagnetism.Curved.Fast.Data.strip K)
```

Definition:

```lean
def Data.sobolev (D : Data) (L : Law) (h : ContDiff ℝ 2 D.R)
    (hk : 0 ≤ K) (hb : LocalH2 D.V K) : Classical L (strip K) :=
  D.classical L (h.of_le (by decide)) (fun _ ht => ⟨_, hb.regular hk (D.smooth h) ht⟩)
```
