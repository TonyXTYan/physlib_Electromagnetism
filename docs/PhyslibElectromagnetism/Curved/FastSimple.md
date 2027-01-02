# Nonlinear simple waves in the full transverse current equations

Module `PhyslibElectromagnetism.Curved.FastSimple`, source [`PhyslibElectromagnetism/Curved/FastSimple.lean`](../../../PhyslibElectromagnetism/Curved/FastSimple.lean).

One invariant is prescribed as a constant S₀ and the other is arbitrary
differentiable data R₀ > S₀. The speed varies with R₀. The solution
has the exact Jacobian denominator 1 + t V′ and propagates inside the
light cone. Slopes bounded initially give a common time interval for
existence, and rarefactive data give all future times.

### `PhyslibElectromagnetism.Curved.Fast.reconstruct`

Reconstruct rapidity and the density coordinate from an ordered
pair of Riemann invariants.

```lean
def PhyslibElectromagnetism.Curved.Fast.reconstruct (f g : PhyslibElectromagnetism.Curved.Fast.Profile)
  (h : ∀ (t x : ℝ), g t x < f t x) : PhyslibElectromagnetism.Curved.Fast.Flow
```

Definition:

```lean
def reconstruct (f g : Profile) (h : ∀ t x, g t x < f t x) : Flow where
  y t x := (f t x + g t x)/2
  q t x := (f t x - g t x)/4
  positive t x := div_pos (sub_pos.mpr (h t x)) (by norm_num)
```

### `PhyslibElectromagnetism.Curved.Fast.right_eq`

Reconstruction preserves the right invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.right_eq {f g : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : ∀ (t x : ℝ), g t x < f t x) (t x : ℝ) :
  (PhyslibElectromagnetism.Curved.Fast.reconstruct f g h).R t x = f t x
```

Hypotheses:

- `h : ∀ (t x : ℝ), g t x < f t x`

### `PhyslibElectromagnetism.Curved.Fast.left_eq`

Reconstruction preserves the left invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.left_eq {f g : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : ∀ (t x : ℝ), g t x < f t x) (t x : ℝ) :
  (PhyslibElectromagnetism.Curved.Fast.reconstruct f g h).S t x = g t x
```

Hypotheses:

- `h : ∀ (t x : ℝ), g t x < f t x`

### `PhyslibElectromagnetism.Curved.Fast.reconstruct_solves`

Every ordered solution of the diagonal system satisfies the
physical conservation laws of the conducting fluid and field.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.reconstruct_solves {t x a b c d : ℝ}
  {f g : PhyslibElectromagnetism.Curved.Fast.Profile} (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ∀ (t x : ℝ), g t x < f t x) (hf : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b)
  (hg : PhyslibElectromagnetism.Curved.Fast.Jet g t x c d)
  (hr : a + PhyslibElectromagnetism.Curved.Fast.speed (f t x) (g t x) * b = 0)
  (hs : c + PhyslibElectromagnetism.Curved.Fast.speed (g t x) (f t x) * d = 0) :
  PhyslibElectromagnetism.Curved.Fast.Solves L
    (PhyslibElectromagnetism.Curved.Fast.reconstruct f g h) t x
```

Hypotheses:

- `h : ∀ (t x : ℝ), g t x < f t x`
- `hf : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b`
- `hg : PhyslibElectromagnetism.Curved.Fast.Jet g t x c d`
- `hr : a + PhyslibElectromagnetism.Curved.Fast.speed (f t x) (g t x) * b = 0`
- `hs : c + PhyslibElectromagnetism.Curved.Fast.speed (g t x) (f t x) * d = 0`

### `PhyslibElectromagnetism.Curved.Fast.Data`

Initial data for a finite-amplitude right simple wave.

```lean
structure PhyslibElectromagnetism.Curved.Fast.Data : Type
```

Definition:

```lean
structure Data where
  R : ℝ → ℝ
  S : ℝ
  diff : Differentiable ℝ R
  gap : ∀ x, S < R x
```

### `PhyslibElectromagnetism.Curved.Fast.Data.V`

Initial characteristic velocity.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.V (D : PhyslibElectromagnetism.Curved.Fast.Data) (ξ : ℝ) :
  ℝ
```

Definition:

```lean
def V (D : Data) (ξ : ℝ) := speed (D.R ξ) D.S
```

### `PhyslibElectromagnetism.Curved.Fast.Data.gradient`

Speed gradient with respect to the initial label.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.gradient (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (ξ : ℝ) : HasDerivAt D.V (3 / (4 * Real.cosh ((3 * D.R ξ + D.S) / 4) ^ 2) * deriv D.R ξ) ξ
```

### `PhyslibElectromagnetism.Curved.Fast.Data.causal`

Causality of the initial velocity profile.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.causal (D : PhyslibElectromagnetism.Curved.Fast.Data) :
  PhyslibElectromagnetism.Curved.Fast.Causal D.V
```

### `PhyslibElectromagnetism.Curved.Fast.Data.wave`

Right invariant propagated along the nonlinear characteristics.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.wave (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (t x : ℝ) : ℝ
```

Definition:

```lean
def wave (D : Data) (t x : ℝ) := D.R (foot D.V t x)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.order`

All values retain strict separation from vacuum.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.order (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (t x : ℝ) : D.S < D.wave t x
```

### `PhyslibElectromagnetism.Curved.Fast.Data.flow`

The reconstructed physical solution. Its equations are established
on regular slices, with no continuation claimed after shocks.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.flow (D : PhyslibElectromagnetism.Curved.Fast.Data) :
  PhyslibElectromagnetism.Curved.Fast.Flow
```

Definition:

```lean
def flow (D : Data) :=
  reconstruct D.wave (fun _ _ => D.S) D.order
```

### `PhyslibElectromagnetism.Curved.Fast.Data.initial`

Values of both invariants at the initial time.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.initial (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (x : ℝ) : D.flow.R 0 x = D.R x ∧ D.flow.S 0 x = D.S
```

### `PhyslibElectromagnetism.Curved.Fast.Data.travels`

On each regular slice the invariant values are transported unchanged.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.travels {t «δ» : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ») (ξ : ℝ) :
  D.flow.R t (PhyslibElectromagnetism.Curved.Fast.ray D.V t ξ) = D.R ξ ∧
    D.flow.S t (PhyslibElectromagnetism.Curved.Fast.ray D.V t ξ) = D.S
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Data.slope`

Exact spatial derivative, including nonlinear steepening.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.slope (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (t x : ℝ) : ℝ
```

Definition:

```lean
def slope (D : Data) (t x : ℝ) :=
  _root_.deriv D.R (foot D.V t x) / jac D.V t (foot D.V t x)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.wave_jet`

Both first derivatives and the transport equation follow by
differentiating the inverse characteristic map.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.wave_jet {t «δ» : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ») (x : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.Jet D.wave t x
    (-PhyslibElectromagnetism.Curved.Fast.speed (D.wave t x) D.S * D.slope t x) (D.slope t x)
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Data.solves`

The nonlinear simple wave satisfies all physical current equations.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.solves {t «δ» : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ») (x : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.Solves L D.flow t x
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ»`

### `PhyslibElectromagnetism.Curved.Fast.Data.rarefaction`

Nondecreasing initial data produce a global future solution.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.rarefaction {t : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (h : Monotone D.R) (ht : 0 ≤ t) :
  PhyslibElectromagnetism.Curved.Fast.Regular D.V t 1
```

Hypotheses:

- `h : Monotone D.R`
- `ht : 0 ≤ t`

### `PhyslibElectromagnetism.Curved.Fast.Data.lifespan`

A uniform lifespan controlled solely by the derivative of the
initial invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.lifespan {t : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) {K : ℝ} (h : ∀ (ξ : ℝ), |deriv D.R ξ| ≤ K)
  (ht : |t| * K < 1) : PhyslibElectromagnetism.Curved.Fast.Regular D.V t (1 - |t| * K)
```

Hypotheses:

- `h : ∀ (ξ : ℝ), |deriv D.R ξ| ≤ K`
- `ht : |t| * K < 1`
