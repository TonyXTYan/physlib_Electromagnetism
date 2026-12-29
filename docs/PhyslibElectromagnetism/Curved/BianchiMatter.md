# From covariant fluid dynamics to proper-time balance

Module `PhyslibElectromagnetism.Curved.BianchiMatter`, source [`PhyslibElectromagnetism/Curved/BianchiMatter.lean`](../../../PhyslibElectromagnetism/Curved/BianchiMatter.lean).

The actual volume density, comoving energy balance, Euler equations
and baryon continuity are evaluated with the gravitational chart.
The flow regularity needed for the metric follows from its ODE.

### `PhyslibElectromagnetism.Curved.Bianchi.twice`

Solutions of the evolution system acquire the two derivatives
needed for the metric, without a separate regularity hypothesis.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.twice {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {γ a b : ℝ} (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s) :
  ContDiffOn ℝ 2 f (Set.Ioo a b)
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`

### `PhyslibElectromagnetism.Curved.Bianchi.determinant`

Inverse determinant in terms of the physical coordinate volume.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.determinant
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (z : SpaceTime) :
  (Matrix.of ((PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp z)).det =
    -(PhyslibElectromagnetism.Curved.Bianchi.volume (f (z.val 3 (Sum.inl 0))) ^ 2)⁻¹
```

### `PhyslibElectromagnetism.Curved.Bianchi.weight`

The physical spacetime volume weight is exactly the comoving volume.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.weight {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {z : SpaceTime} (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))) :
  PhyslibElectromagnetism.Curved.Gravity.weight (PhyslibElectromagnetism.Curved.Bianchi.chart f) z =
    PhyslibElectromagnetism.Curved.Bianchi.volume (f (z.val 3 (Sum.inl 0)))
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`

### `PhyslibElectromagnetism.Curved.Bianchi.regular`

A C² physical path supplies a regular chart for metric work and
the action principles.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.regular
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h : ContDiffAt ℝ 2 f (z.val 3 (Sum.inl 0))) :
  PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f) z
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ContDiffAt ℝ 2 f (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.lift`

Lift a homogeneous scalar quantity to spacetime.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.lift (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State)
  (q : PhyslibElectromagnetism.Curved.Bianchi.State → ℝ) (y : SpaceTime) : ℝ
```

Definition:

```lean
def lift (f : ℝ → State) (q : State → ℝ) (y : SpaceTime 3) := q (f (y T₀))
```

### `PhyslibElectromagnetism.Curved.Bianchi.comoving`

Comoving fluid velocity as a covector.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.comoving :
  SpaceTime → (i : PhyslibElectromagnetism.Curved.Idx) → ℝ
```

Definition:

```lean
def comoving (_ : SpaceTime 3) := -Fluid.rest
```

### `PhyslibElectromagnetism.Curved.Bianchi.velocity`

Raising the comoving velocity gives the time coordinate vector.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.velocity
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (z : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Magnetofluid.velocity
      (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      PhyslibElectromagnetism.Curved.Bianchi.comoving z i =
    PhyslibElectromagnetism.Curved.Fluid.rest i
```

### `PhyslibElectromagnetism.Curved.Bianchi.unit`

Proper-time normalisation of the comoving clock.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.unit (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State)
  (z : SpaceTime) :
  ∑ i,
      PhyslibElectromagnetism.Curved.Magnetofluid.velocity
          (PhyslibElectromagnetism.Curved.Bianchi.chart f)
          PhyslibElectromagnetism.Curved.Bianchi.comoving z i *
        PhyslibElectromagnetism.Curved.Bianchi.comoving z i =
    -1
```

### `PhyslibElectromagnetism.Curved.Bianchi.along`

Comoving derivatives of homogeneous scalars are ordinary time derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.along {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {z : SpaceTime} {q : PhyslibElectromagnetism.Curved.Bianchi.State → ℝ} {r : ℝ}
  (h : HasDerivAt (fun s => q (f s)) r (z.val 3 (Sum.inl 0))) :
  PhyslibElectromagnetism.Curved.Magnetofluid.along (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      PhyslibElectromagnetism.Curved.Bianchi.comoving
      (PhyslibElectromagnetism.Curved.Bianchi.lift f q) z =
    r
```

Hypotheses:

- `h : HasDerivAt (fun s => q (f s)) r (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.expansion`

The covariant expansion is the sum of the three directional rates.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.expansion
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hr :
    PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      z)
  (hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))) :
  PhyslibElectromagnetism.Curved.Magnetofluid.expansion
      (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      PhyslibElectromagnetism.Curved.Bianchi.comoving z =
    PhyslibElectromagnetism.Curved.Bianchi.theta (f (z.val 3 (Sum.inl 0)))
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f) z`
- `hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.geodesic`

Worldlines at fixed spatial coordinates are geodesics of this
metric.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.geodesic
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hr :
    PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      z)
  (hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0)))
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Magnetofluid.acceleration
      (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      PhyslibElectromagnetism.Curved.Bianchi.comoving z j =
    0
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f) z`
- `hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.euler`

The rest-space pressure gradient and material acceleration vanish
for every homogeneous pressure law with a time derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.euler {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hr :
    PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      z)
  (hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0)))
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (γ : ℝ) (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Magnetofluid.euler (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      PhyslibElectromagnetism.Curved.Bianchi.comoving
      (PhyslibElectromagnetism.Curved.Bianchi.lift f PhyslibElectromagnetism.Curved.Bianchi.energy)
      (PhyslibElectromagnetism.Curved.Bianchi.lift f
        (PhyslibElectromagnetism.Curved.Bianchi.pressure γ))
      z j =
    0
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f) z`
- `hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.balances_iff`

Covariant baryon and material energy conservation are equivalent
to the two scalar thermal evolution equations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.balances_iff
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hr :
    PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f)
      z)
  (hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0)))
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (γ : ℝ) :
  PhyslibElectromagnetism.Curved.Magnetofluid.continuity
        (PhyslibElectromagnetism.Curved.Bianchi.chart f)
        PhyslibElectromagnetism.Curved.Bianchi.comoving
        (PhyslibElectromagnetism.Curved.Bianchi.lift f fun x => x 4) z ∧
      PhyslibElectromagnetism.Curved.Magnetofluid.energy
          (PhyslibElectromagnetism.Curved.Bianchi.chart f)
          PhyslibElectromagnetism.Curved.Bianchi.comoving
          (PhyslibElectromagnetism.Curved.Bianchi.lift f
            PhyslibElectromagnetism.Curved.Bianchi.energy)
          (PhyslibElectromagnetism.Curved.Bianchi.lift f
            (PhyslibElectromagnetism.Curved.Bianchi.pressure γ))
          z =
        0 ↔
    v 4 =
        -PhyslibElectromagnetism.Curved.Bianchi.theta (f (z.val 3 (Sum.inl 0))) *
          f (z.val 3 (Sum.inl 0)) 4 ∧
      v 5 =
        -γ * PhyslibElectromagnetism.Curved.Bianchi.theta (f (z.val 3 (Sum.inl 0))) *
          f (z.val 3 (Sum.inl 0)) 5
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.Gravity.Regular (PhyslibElectromagnetism.Curved.Bianchi.chart f) z`
- `hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`
