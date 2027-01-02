# Einstein equations for a magnetised Bianchi I universe

Module `PhyslibElectromagnetism.Curved.BianchiCurvature`, source [`PhyslibElectromagnetism/Curved/BianchiCurvature.lean`](../../../PhyslibElectromagnetism/Curved/BianchiCurvature.lean).

Compute the Ricci contraction using only the chart, the two kinematic
equations and an arbitrary instantaneous derivative of the state. Compare
the resulting Einstein tensor with the sum of the perfect-fluid and
Maxwell stresses. No constraint or evolution laws enter either calculation.

### `PhyslibElectromagnetism.Curved.Bianchi.ricci`

Covariant Ricci components as functions of the state and its time derivative.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.ricci (x v : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def ricci (x v : State) := diagonal
  (-(2*(v 2 + x 2^2) + v 3 + x 3^2))
  ((v 2 + theta x*x 2) * x 0^2)
  ((v 3 + theta x*x 3) * x 1^2)
```

### `PhyslibElectromagnetism.Curved.Bianchi.scalar`

Scalar curvature in proper time.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.scalar (x v : PhyslibElectromagnetism.Curved.Bianchi.State) :
  ℝ
```

Definition:

```lean
def scalar (x v : State) :=
  2 * (2*v 2 + v 3 + 3*x 2^2 + 2*x 2*x 3 + x 3^2)
```

### `PhyslibElectromagnetism.Curved.Bianchi.einstein`

Einstein tensor in the coordinate basis, prior to imposing any
field equations. The first entry depends only on the initial state.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.einstein (x v : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def einstein (x v : State) := diagonal
  (x 2^2 + 2*x 2*x 3)
  (-(v 2 + v 3 + x 2^2 + x 2*x 3 + x 3^2) * x 0^2)
  (-(2*v 2 + 3*x 2^2) * x 1^2)
```

### `PhyslibElectromagnetism.Curved.Bianchi.ricci_eq`

Ricci follows from the full Riemann tensor of the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.ricci_eq
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h :
    ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s)
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).ricciComp z i j =
    PhyslibElectromagnetism.Curved.Bianchi.ricci (f (z.val 3 (Sum.inl 0))) v i j
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.scalar_eq`

Trace the Ricci tensor with the inverse metric.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.scalar_eq
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h :
    ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s)
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).ricciScalar z =
    PhyslibElectromagnetism.Curved.Bianchi.scalar (f (z.val 3 (Sum.inl 0))) v
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.einstein_eq`

All sixteen components of the Einstein tensor from the metric.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.einstein_eq
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h :
    ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s)
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).einsteinComp z i j =
    PhyslibElectromagnetism.Curved.Bianchi.einstein (f (z.val 3 (Sum.inl 0))) v i j
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.axial`

Unit-strength axial magnetic two-form in the coordinate basis.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.axial (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def axial (i j : Idx) : ℝ :=
  if i = X₁ ∧ j = Y₂ then 1 else if i = Y₂ ∧ j = X₁ then -1 else 0
```

### `PhyslibElectromagnetism.Curved.Bianchi.magnetic`

Maxwell field with comoving magnetic induction B.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.magnetic (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def magnetic (x : State) (i j : Idx) := (x 0^2 * x 6) * axial i j
```

### `PhyslibElectromagnetism.Curved.Bianchi.ideal`

The comoving observer sees no electric field.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.ideal (x : PhyslibElectromagnetism.Curved.Bianchi.State) :
  PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.Bianchi.magnetic x)
      PhyslibElectromagnetism.Curved.Fluid.rest =
    0
```

### `PhyslibElectromagnetism.Curved.Bianchi.magnetic_square`

The Maxwell invariant is 2B².

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.magnetic_square
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x) :
  PhyslibElectromagnetism.Curved.invariant (PhyslibElectromagnetism.Curved.Bianchi.inverse x)
      (PhyslibElectromagnetism.Curved.Bianchi.magnetic x) =
    2 * x 6 ^ 2
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x`

### `PhyslibElectromagnetism.Curved.Bianchi.total`

The source is the sum of covariant perfect-fluid and Maxwell stresses.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.total (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def total (γ : ℝ) (x : State) (i j : Idx) :=
  Fluid.perfect (metric x) (-Fluid.rest) (energy x) (pressure γ x) i j +
  stress (metric x) (inverse x) (magnetic x) i j
```

### `PhyslibElectromagnetism.Curved.Bianchi.total_eq`

Equal electromagnetic energy density and transverse pressure, with
the opposite longitudinal contribution, follow from the two-form.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.total_eq {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x) (γ : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  8 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.total γ x i j =
    PhyslibElectromagnetism.Curved.Bianchi.diagonal
      (8 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.energy x + x 6 ^ 2)
      ((8 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.pressure γ x + x 6 ^ 2) * x 0 ^ 2)
      ((8 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.pressure γ x - x 6 ^ 2) * x 1 ^ 2) i j
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x`

### `PhyslibElectromagnetism.Curved.Bianchi.einstein_iff`

The Einstein equations are equivalent to one constraint and the
two evolution equations for the logarithmic expansion rates.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.einstein_iff
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h :
    ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s)
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (γ : ℝ) :
  (∀ (i j : Fin 1 ⊕ Fin 3),
      (PhyslibElectromagnetism.Curved.Bianchi.chart f).einsteinComp z i j =
        8 * Real.pi *
          PhyslibElectromagnetism.Curved.Bianchi.total γ (f (z.val 3 (Sum.inl 0))) i j) ↔
    PhyslibElectromagnetism.Curved.Bianchi.constraint (f (z.val 3 (Sum.inl 0))) = 0 ∧
      v 2 = PhyslibElectromagnetism.Curved.Bianchi.dh γ (f (z.val 3 (Sum.inl 0))) ∧
        v 3 = PhyslibElectromagnetism.Curved.Bianchi.dk γ (f (z.val 3 (Sum.inl 0)))
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`
