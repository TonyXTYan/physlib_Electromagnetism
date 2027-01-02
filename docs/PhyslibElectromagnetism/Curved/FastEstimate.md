# Exact H² propagation along nonlinear characteristics

Module `PhyslibElectromagnetism.Curved.FastEstimate`, source [`PhyslibElectromagnetism/Curved/FastEstimate.lean`](../../../PhyslibElectromagnetism/Curved/FastEstimate.lean).

For speed data V and Jacobian J, first and second spatial derivatives
are V′/J and V″/J³. The moving-interval H² identity follows by a
change of variables. In particular, before |t|K = 1/2 the norm
squared is bounded by 32 times its initial value.

### `PhyslibElectromagnetism.Curved.Fast.advect`

Evolved characteristic speed in Eulerian coordinates.

```lean
def PhyslibElectromagnetism.Curved.Fast.advect (V : ℝ → ℝ) (t x : ℝ) : ℝ
```

Definition:

```lean
def advect (V : ℝ → ℝ) (t x : ℝ) := V (foot V t x)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.speed_eq`

This is the speed of the reconstructed magnetic simple wave.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.speed_eq (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (t x : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.speed (D.flow.R t x) (D.flow.S t x) =
    PhyslibElectromagnetism.Curved.Fast.advect D.V t x
```

### `PhyslibElectromagnetism.Curved.Fast.Causal.burgers`

The speed solves the inviscid Burgers equation.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.burgers {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (x : ℝ) :
  have d :=
    deriv V (PhyslibElectromagnetism.Curved.Fast.foot V t x) /
      PhyslibElectromagnetism.Curved.Fast.jac V t (PhyslibElectromagnetism.Curved.Fast.foot V t x);
  PhyslibElectromagnetism.Curved.Fast.Jet (PhyslibElectromagnetism.Curved.Fast.advect V) t x
    (-PhyslibElectromagnetism.Curved.Fast.advect V t x * d) d
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.first`

Spatial slope as an exact rational function of the initial slope.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.first {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») :
  deriv (PhyslibElectromagnetism.Curved.Fast.advect V t) = fun x =>
    deriv V (PhyslibElectromagnetism.Curved.Fast.foot V t x) /
      PhyslibElectromagnetism.Curved.Fast.jac V t (PhyslibElectromagnetism.Curved.Fast.foot V t x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.second`

The second derivative carries three powers of the inverse Jacobian.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.second {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (hv : ContDiff ℝ 2 V) :
  deriv (deriv (PhyslibElectromagnetism.Curved.Fast.advect V t)) = fun x =>
    deriv (deriv V) (PhyslibElectromagnetism.Curved.Fast.foot V t x) /
      PhyslibElectromagnetism.Curved.Fast.jac V t (PhyslibElectromagnetism.Curved.Fast.foot V t x) ^
        3
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`
- `hv : ContDiff ℝ 2 V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.h2_identity`

H² energy on the Eulerian interval bounded by the two fluid-wave
characteristics through a and b.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.h2_identity {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (hv : ContDiff ℝ 2 V) (a b : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.h2 (PhyslibElectromagnetism.Curved.Fast.advect V t)
      (PhyslibElectromagnetism.Curved.Fast.ray V t a)
      (PhyslibElectromagnetism.Curved.Fast.ray V t b) =
    ∫ (ξ : ℝ) in a..b,
      V ξ ^ 2 * PhyslibElectromagnetism.Curved.Fast.jac V t ξ +
          deriv V ξ ^ 2 / PhyslibElectromagnetism.Curved.Fast.jac V t ξ +
        deriv (deriv V) ξ ^ 2 / PhyslibElectromagnetism.Curved.Fast.jac V t ξ ^ 5
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`
- `hv : ContDiff ℝ 2 V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.h2_bound`

A priori H² estimate for the characteristic coordinate up to half
the time supplied by the uniformly local H² bound.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.h2_bound {V : ℝ → ℝ} {t a b K : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V) (hv : ContDiff ℝ 2 V)
  (hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K) (hk : 0 ≤ K) (ht : |t| * K ≤ 1 / 2)
  (hab : a ≤ b) :
  PhyslibElectromagnetism.Curved.Fast.h2 (PhyslibElectromagnetism.Curved.Fast.advect V t)
      (PhyslibElectromagnetism.Curved.Fast.ray V t a)
      (PhyslibElectromagnetism.Curved.Fast.ray V t b) ≤
    32 * PhyslibElectromagnetism.Curved.Fast.h2 V a b
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hv : ContDiff ℝ 2 V`
- `hb : PhyslibElectromagnetism.Curved.Fast.LocalH2 V K`
- `hk : 0 ≤ K`
- `ht : |t| * K ≤ 1 / 2`
- `hab : a ≤ b`
