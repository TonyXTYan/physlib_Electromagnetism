# Nonlinear characteristic coordinates up to crossing

Module `PhyslibElectromagnetism.Curved.FastRays`, source [`PhyslibElectromagnetism/Curved/FastRays.lean`](../../../PhyslibElectromagnetism/Curved/FastRays.lean).

A bounded initial velocity V determines each ray X(t,ξ) = ξ + t V(ξ).
Surjectivity is unconditional for continuous subluminal V. A positive
lower bound for the spatial Jacobian on one slice implies a unique
footpoint there, as well as differentiability along arbitrary curves
through that slice. No derivatives of the inverse map are assumed.

### `PhyslibElectromagnetism.Curved.Fast.ray`

Characteristic through the label ξ.

```lean
def PhyslibElectromagnetism.Curved.Fast.ray (V : ℝ → ℝ) (t ξ : ℝ) : ℝ
```

Definition:

```lean
def ray (V : ℝ → ℝ) (t ξ : ℝ) := ξ + t * V ξ
```

### `PhyslibElectromagnetism.Curved.Fast.foot`

A footpoint on the initial slice. Uniqueness is proved in the
pre-crossing region.

```lean
def PhyslibElectromagnetism.Curved.Fast.foot (V : ℝ → ℝ) (t x : ℝ) : ℝ
```

Definition:

```lean
def foot (V : ℝ → ℝ) (t x : ℝ) := Function.invFun (ray V t) x
```

### `PhyslibElectromagnetism.Curved.Fast.jac`

Spatial Jacobian of the characteristic map.

```lean
def PhyslibElectromagnetism.Curved.Fast.jac (V : ℝ → ℝ) (t ξ : ℝ) : ℝ
```

Definition:

```lean
def jac (V : ℝ → ℝ) (t ξ : ℝ) := 1 + t * _root_.deriv V ξ
```

### `PhyslibElectromagnetism.Curved.Fast.Causal`

A differentiable subluminal velocity profile.

```lean
structure PhyslibElectromagnetism.Curved.Fast.Causal (V : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Causal (V : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ V
  bound : ∀ ξ, |V ξ| < 1
```

### `PhyslibElectromagnetism.Curved.Fast.Regular`

Jacobian lower bound at a single time.

```lean
def PhyslibElectromagnetism.Curved.Fast.Regular (V : ℝ → ℝ) (t «δ» : ℝ) : Prop
```

Definition:

```lean
def Regular (V : ℝ → ℝ) (t δ : ℝ) : Prop := 0 < δ ∧ ∀ ξ, δ ≤ jac V t ξ
```

### `PhyslibElectromagnetism.Curved.Fast.Causal.shift`

The displacement of a characteristic lies in the light cone.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.shift {V : ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V) (t ξ : ℝ) : |t * V ξ| ≤ |t|
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.hit`

Before or after crossing, at least one ray meets each event.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.hit {V : ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V) (t x : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.ray V t (PhyslibElectromagnetism.Curved.Fast.foot V t x) = x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.cone`

Causality of the domain of dependence.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.cone {V : ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V) (t x : ℝ) :
  |x - PhyslibElectromagnetism.Curved.Fast.foot V t x| ≤ |t|
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.rate`

Exact spatial derivative along a ray.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.rate {V : ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V) (t ξ : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Fast.ray V t)
    (PhyslibElectromagnetism.Curved.Fast.jac V t ξ) ξ
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`

### `PhyslibElectromagnetism.Curved.Fast.Causal.separation`

Uniform lower bound on separation of rays.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.separation {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (u v : ℝ) :
  «δ» * |u - v| ≤
    |PhyslibElectromagnetism.Curved.Fast.ray V t u - PhyslibElectromagnetism.Curved.Fast.ray V t v|
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.back`

Footpoints are unique on every regular time slice.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.back {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (ξ : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.foot V t (PhyslibElectromagnetism.Curved.Fast.ray V t ξ) = ξ
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.estimate`

Explicit spacetime continuity estimate for the footpoint. Only the
base time t must be regular.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.estimate {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (s z x : ℝ) :
  |PhyslibElectromagnetism.Curved.Fast.foot V s z -
        PhyslibElectromagnetism.Curved.Fast.foot V t x| ≤
    (|z - x| + |t - s|) / «δ»
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.cont`

The inverse characteristic coordinate is continuous at any event
with a regular time slice.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.cont {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (x : ℝ) :
  ContinuousAt (Function.uncurry (PhyslibElectromagnetism.Curved.Fast.foot V)) (t, x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Causal.jet`

The inverse characteristic Jacobian gives both derivatives of the
footpoint. The proof differentiates the defining relation along a
curve using the one-variable inverse theorem.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Causal.jet {V : ℝ → ℝ} {t «δ» : ℝ}
  (h : PhyslibElectromagnetism.Curved.Fast.Causal V)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ») (x : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.Jet (PhyslibElectromagnetism.Curved.Fast.foot V) t x
    (-V (PhyslibElectromagnetism.Curved.Fast.foot V t x) /
      PhyslibElectromagnetism.Curved.Fast.jac V t (PhyslibElectromagnetism.Curved.Fast.foot V t x))
    (1 /
      PhyslibElectromagnetism.Curved.Fast.jac V t (PhyslibElectromagnetism.Curved.Fast.foot V t x))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Causal V`
- `hr : PhyslibElectromagnetism.Curved.Fast.Regular V t «δ»`
