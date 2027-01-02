# Strict hyperbolicity and causal characteristic speeds

Module `PhyslibElectromagnetism.Curved.FastSpeeds`, source [`PhyslibElectromagnetism/Curved/FastSpeeds.lean`](../../../PhyslibElectromagnetism/Curved/FastSpeeds.lean).

Diagonalise the two primitive equations by R = y + 2q and S = y − 2q.
The two speeds are the relativistic compositions of the material
velocity with ±tanh q. In the nonvacuum region R > S they are distinct
and strictly between −1 and 1.

### `PhyslibElectromagnetism.Curved.Fast.Jet.linear`

Linear combinations preserve the full curve derivative rule.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Jet.linear {t x a b c d : ℝ}
  {f g : PhyslibElectromagnetism.Curved.Fast.Profile}
  (hf : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b)
  (hg : PhyslibElectromagnetism.Curved.Fast.Jet g t x c d) (A B : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.Jet (fun s z => A * f s z + B * g s z) t x (A * a + B * c)
    (A * b + B * d)
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b`
- `hg : PhyslibElectromagnetism.Curved.Fast.Jet g t x c d`

### `PhyslibElectromagnetism.Curved.Fast.speed`

The two Riemann invariants travel with speeds speed R S and speed S R.

```lean
def PhyslibElectromagnetism.Curved.Fast.speed (R S : ℝ) : ℝ
```

Definition:

```lean
def speed (R S : ℝ) := tanh ((3 * R + S) / 4)
```

### `PhyslibElectromagnetism.Curved.Fast.Flow.R`

Right-going Riemann invariant.

```lean
def PhyslibElectromagnetism.Curved.Fast.Flow.R (F : PhyslibElectromagnetism.Curved.Fast.Flow)
  (t x : ℝ) : ℝ
```

Definition:

```lean
def Flow.R (F : Flow) (t x : ℝ) := F.y t x + 2 * F.q t x
```

### `PhyslibElectromagnetism.Curved.Fast.Flow.S`

Left-going Riemann invariant.

```lean
def PhyslibElectromagnetism.Curved.Fast.Flow.S (F : PhyslibElectromagnetism.Curved.Fast.Flow)
  (t x : ℝ) : ℝ
```

Definition:

```lean
def Flow.S (F : Flow) (t x : ℝ) := F.y t x - 2 * F.q t x
```

### `PhyslibElectromagnetism.Curved.Fast.Flow.ordered`

Every nonvacuum event lies in the strict ordering region.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Flow.ordered (F : PhyslibElectromagnetism.Curved.Fast.Flow)
  (t x : ℝ) : F.S t x < F.R t x
```

### `PhyslibElectromagnetism.Curved.Fast.tanh_rate`

Derivative of the speed as a function of the combined rapidity.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.tanh_rate (z : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z
```

### `PhyslibElectromagnetism.Curved.Fast.tanh_increasing`

Hyperbolic tangent is strictly increasing.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.tanh_increasing : StrictMono Real.tanh
```

### `PhyslibElectromagnetism.Curved.Fast.subluminal`

No characteristic can reach the light cone at finite rapidity.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.subluminal (R S : ℝ) :
  |PhyslibElectromagnetism.Curved.Fast.speed R S| < 1
```

### `PhyslibElectromagnetism.Curved.Fast.hyperbolic`

Strict hyperbolicity follows from positive density.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.hyperbolic {R S : ℝ} (h : S < R) :
  PhyslibElectromagnetism.Curved.Fast.speed S R < PhyslibElectromagnetism.Curved.Fast.speed R S
```

Hypotheses:

- `h : S < R`

### `PhyslibElectromagnetism.Curved.Fast.nonlinear`

Both fields are genuinely nonlinear, with strictly positive derivative
of each speed in the corresponding invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.nonlinear (R S : ℝ) :
  HasDerivAt (fun z => PhyslibElectromagnetism.Curved.Fast.speed z S)
      (3 / (4 * Real.cosh ((3 * R + S) / 4) ^ 2)) R ∧
    0 < 3 / (4 * Real.cosh ((3 * R + S) / 4) ^ 2)
```

### `PhyslibElectromagnetism.Curved.Fast.sound`

Rest-frame squared speed as the sum of thermal and magnetic restoring
terms divided by total inertia.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.sound (L : PhyslibElectromagnetism.Curved.Fast.Law) (y q : ℝ)
  (hq : 0 < q) :
  have U := PhyslibElectromagnetism.Curved.Fast.state L y q hq;
  Real.tanh q ^ 2 = (2 * U.p + U.b ^ 2 / (4 * Real.pi)) / (U.e + U.p + U.b ^ 2 / (4 * Real.pi))
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibElectromagnetism.Curved.Fast.diagonal`

The two primitive equations diagonalise with a constant change
of dependent variables and strictly positive row multipliers.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.diagonal (y q a b c d : ℝ) :
  PhyslibElectromagnetism.Curved.Fast.massEq y q a b c d = 0 ∧
      PhyslibElectromagnetism.Curved.Fast.forceEq y q a b c d = 0 ↔
    a + 2 * c + PhyslibElectromagnetism.Curved.Fast.speed (y + 2 * q) (y - 2 * q) * (b + 2 * d) =
        0 ∧
      a - 2 * c + PhyslibElectromagnetism.Curved.Fast.speed (y - 2 * q) (y + 2 * q) * (b - 2 * d) =
        0
```

### `PhyslibElectromagnetism.Curved.Fast.transport_iff`

All six physical current balances are equivalent to transport of
the two Riemann invariants along the magnetosonic characteristics.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.transport_iff {t x a b c d : ℝ}
  {F : PhyslibElectromagnetism.Curved.Fast.Flow} (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b)
  (hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d) :
  PhyslibElectromagnetism.Curved.Fast.Balance L F t x ↔
    a + 2 * c + PhyslibElectromagnetism.Curved.Fast.speed (F.R t x) (F.S t x) * (b + 2 * d) = 0 ∧
      a - 2 * c + PhyslibElectromagnetism.Curved.Fast.speed (F.S t x) (F.R t x) * (b - 2 * d) = 0
```

Hypotheses:

- `hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b`
- `hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d`

### `PhyslibElectromagnetism.Curved.Fast.Jet.right`

Time and space derivatives for the right invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Jet.right {t x a b c d : ℝ}
  {F : PhyslibElectromagnetism.Curved.Fast.Flow}
  (hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b)
  (hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d) :
  PhyslibElectromagnetism.Curved.Fast.Jet F.R t x (a + 2 * c) (b + 2 * d)
```

Hypotheses:

- `hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b`
- `hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d`

### `PhyslibElectromagnetism.Curved.Fast.Jet.left`

Time and space derivatives for the left invariant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Jet.left {t x a b c d : ℝ}
  {F : PhyslibElectromagnetism.Curved.Fast.Flow}
  (hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b)
  (hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d) :
  PhyslibElectromagnetism.Curved.Fast.Jet F.S t x (a - 2 * c) (b - 2 * d)
```

Hypotheses:

- `hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b`
- `hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d`

### `PhyslibElectromagnetism.Curved.Fast.Solves`

A pointwise classical solution of the transverse system.

```lean
def PhyslibElectromagnetism.Curved.Fast.Solves (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (F : PhyslibElectromagnetism.Curved.Fast.Flow) (t x : ℝ) : Prop
```

Definition:

```lean
def Solves (L : Law) (F : Flow) (t x : ℝ) :=
  (∃ a b c d, Jet F.y t x a b ∧ Jet F.q t x c d) ∧ Balance L F t x
```
