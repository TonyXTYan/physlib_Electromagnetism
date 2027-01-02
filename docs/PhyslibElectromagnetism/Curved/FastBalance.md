# Differentiating the magnetic stress currents

Module `PhyslibElectromagnetism.Curved.FastBalance`, source [`PhyslibElectromagnetism/Curved/FastBalance.lean`](../../../PhyslibElectromagnetism/Curved/FastBalance.lean).

Apply conservation to the lab currents themselves. The caloric law and
frozen-in field per baryon are held fixed. Baryon balance and the normal
momentum equation determine the evolution. Energy and induction are
then consequences, even for a fluid instantaneously at rest.

### `PhyslibElectromagnetism.Curved.Fast.Profile`

A real field on the time-space plane.

```lean
abbrev PhyslibElectromagnetism.Curved.Fast.Profile : Type
```

Definition:

```lean
abbrev Profile := ℝ → ℝ → ℝ
```

### `PhyslibElectromagnetism.Curved.Fast.Jet`

First derivatives tested along all differentiable spacetime curves.
This includes the coordinate lines and the moving characteristics.

```lean
def PhyslibElectromagnetism.Curved.Fast.Jet (f : PhyslibElectromagnetism.Curved.Fast.Profile)
  (t x a b : ℝ) : Prop
```

Definition:

```lean
def Jet (f : Profile) (t x a b : ℝ) : Prop :=
  ∀ {u v : ℝ → ℝ} {s u' v' : ℝ}, u s = t → v s = x → HasDerivAt u u' s →
    HasDerivAt v v' s → HasDerivAt (fun r => f (u r) (v r)) (a*u' + b*v') s
```

### `PhyslibElectromagnetism.Curved.Fast.Jet.time`

Time derivative with spatial position fixed.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Jet.time {t x a b : ℝ}
  {f : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b) : HasDerivAt (fun r => f r x) a t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b`

### `PhyslibElectromagnetism.Curved.Fast.Jet.space`

Space derivative with time fixed.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Jet.space {t x a b : ℝ}
  {f : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b) : HasDerivAt (f t) b x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.Jet f t x a b`

### `PhyslibElectromagnetism.Curved.Fast.Flow`

Nonvacuum profiles in the rapidity and density coordinates.

```lean
structure PhyslibElectromagnetism.Curved.Fast.Flow : Type
```

Definition:

```lean
structure Flow where
  y : Profile
  q : Profile
  positive : ∀ t x, 0 < q t x
```

### `PhyslibElectromagnetism.Curved.Fast.Flow.atPoint`

The physical state at a spacetime event.

```lean
def PhyslibElectromagnetism.Curved.Fast.Flow.atPoint (F : PhyslibElectromagnetism.Curved.Fast.Flow)
  (L : PhyslibElectromagnetism.Curved.Fast.Law) (t x : ℝ) :
  PhyslibElectromagnetism.Curved.Shock.State
```

Definition:

```lean
def Flow.atPoint (F : Flow) (L : Law) (t x : ℝ) :=
  state L (F.y t x) (F.q t x) (F.positive t x)
```

### `PhyslibElectromagnetism.Curved.Fast.residual`

Time derivative of density plus space derivative of flux.

```lean
def PhyslibElectromagnetism.Curved.Fast.residual
  (J : ℝ → ℝ → PhyslibElectromagnetism.Curved.Shock.Current) (t x : ℝ) : ℝ
```

Definition:

```lean
def residual (J : ℝ → ℝ → Current) (t x : ℝ) :=
  _root_.deriv (fun r => (J r x).density) t + _root_.deriv (fun r => (J t r).flux) x
```

### `PhyslibElectromagnetism.Curved.Fast.Balance`

All baryon, induction and total stress equations in the smooth
sector of the planar shock problem.

```lean
def PhyslibElectromagnetism.Curved.Fast.Balance (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (F : PhyslibElectromagnetism.Curved.Fast.Flow) (t x : ℝ) : Prop
```

Definition:

```lean
def Balance (L : Law) (F : Flow) (t x : ℝ) :=
  residual (fun u v => (F.atPoint L u v).baryons) t x = 0 ∧
  residual (fun u v => (F.atPoint L u v).induction) t x = 0 ∧
  ∀ j, residual (fun u v => (F.atPoint L u v).stressCurrent j) t x = 0
```

### `PhyslibElectromagnetism.Curved.Fast.massEq`

Scaled baryon divergence in the comoving frame. Arguments after q
are y_t, y_x, q_t and q_x.

```lean
def PhyslibElectromagnetism.Curved.Fast.massEq (y q a b c d : ℝ) : ℝ
```

Definition:

```lean
def massEq (y q a b c d : ℝ) :=
  2 * cosh q * (cosh y * c + sinh y * d) + sinh q * (sinh y * a + cosh y * b)
```

### `PhyslibElectromagnetism.Curved.Fast.forceEq`

Scaled Euler equation in the normal direction.

```lean
def PhyslibElectromagnetism.Curved.Fast.forceEq (y q a b c d : ℝ) : ℝ
```

Definition:

```lean
def forceEq (y q a b c d : ℝ) :=
  cosh q * (cosh y * a + sinh y * b) + 2 * sinh q * (sinh y * c + cosh y * d)
```

### `PhyslibElectromagnetism.Curved.Fast.stress_residual`

The two nontrivial stress divergences obtained by direct differentiation.
These are lab energy and momentum equations before imposing baryon balance.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.stress_residual {t x a b c d : ℝ}
  {F : PhyslibElectromagnetism.Curved.Fast.Flow} (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b)
  (hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  have y := F.y t x;
  have q := F.q t x;
  have M :=
    PhyslibElectromagnetism.Curved.Fast.scale L * Real.sinh q * Real.cosh q ^ 2 *
      PhyslibElectromagnetism.Curved.Fast.massEq y q a b c d;
  have P :=
    PhyslibElectromagnetism.Curved.Fast.scale L * Real.sinh q ^ 2 * Real.cosh q *
      PhyslibElectromagnetism.Curved.Fast.forceEq y q a b c d;
  PhyslibElectromagnetism.Curved.Fast.residual (fun u v => (F.atPoint L u v).stressCurrent j) t x =
    if j = Sum.inl 0 then -(Real.cosh y * M + Real.sinh y * P)
    else if j = Sum.inr 0 then Real.sinh y * M + Real.cosh y * P else 0
```

Hypotheses:

- `hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b`
- `hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d`

### `PhyslibElectromagnetism.Curved.Fast.balance_iff`

Equivalence between the six physical current equations and the two
primitive evolution equations. No flux or propagation speed is divided out.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.balance_iff {t x a b c d : ℝ}
  {F : PhyslibElectromagnetism.Curved.Fast.Flow} (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b)
  (hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d) :
  PhyslibElectromagnetism.Curved.Fast.Balance L F t x ↔
    PhyslibElectromagnetism.Curved.Fast.massEq (F.y t x) (F.q t x) a b c d = 0 ∧
      PhyslibElectromagnetism.Curved.Fast.forceEq (F.y t x) (F.q t x) a b c d = 0
```

Hypotheses:

- `hy : PhyslibElectromagnetism.Curved.Fast.Jet F.y t x a b`
- `hq : PhyslibElectromagnetism.Curved.Fast.Jet F.q t x c d`
