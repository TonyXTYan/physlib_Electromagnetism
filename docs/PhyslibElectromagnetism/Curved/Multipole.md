# Axial electromagnetic waves of every positive degree

Module `PhyslibElectromagnetism.Curved.Multipole`, source [`PhyslibElectromagnetism/Curved/Multipole.lean`](../../../PhyslibElectromagnetism/Curved/Multipole.lean).

Take the oriented static spherical chart and Gaussian units (G = c = 1)
of `Scattering`. Aφ = T(t)R(r)Uₗ(cos θ) is a separated axisymmetric
odd-parity ansatz. We prove both vacuum Maxwell equations reduce to the
spin-one equation with barrier ℓ(ℓ+1) f/r². At an angular or temporal
node the instantaneous azimuthal divergence vanishes automatically, so
only the reverse implication requires a non-node.

The ℓ = 1 specialisation agrees with the dipole, including its tortoise
momentum, current and power normalisation. No radial endpoint regularity
or existence of scattering solutions is implicit.

### `PhyslibElectromagnetism.Curved.Multipole.potential`

The axial mode has only an azimuthal potential component.

```lean
def PhyslibElectromagnetism.Curved.Multipole.potential (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (l : ℕ) (m : Mode) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = φ₃ then product m.T m.R (profile l) x else 0
```

### `PhyslibElectromagnetism.Curved.Multipole.first`

The first multipole specialises to the existing dipole.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.first
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) :
  PhyslibElectromagnetism.Curved.Multipole.potential 1 m = m.potential
```

### `PhyslibElectromagnetism.Curved.Multipole.radial`

Tortoise radial equation for the common spin-one potential.

```lean
def PhyslibElectromagnetism.Curved.Multipole.radial (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric) (ω r : ℝ) : ℝ
```

Definition:

```lean
def radial (l : ℕ) (m : Mode) (S : StaticSphericalMetric) (ω r : ℝ) : ℝ :=
  S.metricFn r * deriv (m.momentum S) r +
    (ω^2 - eigen l * S.metricFn r / r^2) * m.R r
```

### `PhyslibElectromagnetism.Curved.Multipole.radial_first`

Degree one recovers the dipole radial operator.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.radial_first
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric) (ω r : ℝ) :
  PhyslibElectromagnetism.Curved.Multipole.radial 1 m S ω r = m.radialEquation S ω r
```

### `PhyslibElectromagnetism.Curved.Multipole.homogeneous`

The potential construction gives the Bianchi equation without any
radial equation.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.homogeneous {x : SpaceTime} (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)) :
  PhyslibElectromagnetism.Curved.closed
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Multipole.potential l m))
    x
```

Hypotheses:

- `hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`

### `PhyslibElectromagnetism.Curved.Multipole.divergence_eq`

Full divergence, without dividing by a possibly vanishing mode. In
particular the angular derivative supplies the eigenvalue in the barrier.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.divergence_eq {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x))
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) (ω : ℝ)
  (osc : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0)))
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.divergence
      (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
        (GeneralRelativity.Metrics.Spherical.ginvComp S)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Multipole.potential l m)))
      x j =
    if j = Sum.inr 2 then
      m.T (x.val 3 (Sum.inl 0)) *
            PhyslibElectromagnetism.Curved.Angular.factor l
              (GeneralRelativity.Metrics.Spherical.polar x) /
          S.metricFn (GeneralRelativity.Metrics.Spherical.radius x) *
        PhyslibElectromagnetism.Curved.Multipole.radial l m S ω
          (GeneralRelativity.Metrics.Spherical.radius x)
    else 0
```

Hypotheses:

- `hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
- `osc : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Multipole.vacuum_iff`

For any static spherical profile differentiable at the chosen radius,
vacuum Maxwell at a non-node is equivalent to the radial equation.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.vacuum_iff {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x))
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) (ω : ℝ)
  (osc : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0)))
  (ht : m.T (x.val 3 (Sum.inl 0)) ≠ 0)
  (hp :
    PhyslibElectromagnetism.Curved.Angular.factor l (GeneralRelativity.Metrics.Spherical.polar x) ≠
      0) :
  (PhyslibElectromagnetism.Curved.closed
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Multipole.potential l m))
        x ∧
      ∀ (j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.divergence
            (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
              (GeneralRelativity.Metrics.Spherical.ginvComp S)
              (PhyslibElectromagnetism.Curved.field
                (PhyslibElectromagnetism.Curved.Multipole.potential l m)))
            x j =
          0) ↔
    PhyslibElectromagnetism.Curved.Multipole.radial l m S ω
        (GeneralRelativity.Metrics.Spherical.radius x) =
      0
```

Hypotheses:

- `hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
- `osc : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0))`
- `ht : m.T (x.val 3 (Sum.inl 0)) ≠ 0`
- `hp : PhyslibElectromagnetism.Curved.Angular.factor l (GeneralRelativity.Metrics.Spherical.polar x) ≠ 0`

### `PhyslibElectromagnetism.Curved.Multipole.peak`

All positive degrees peak at the same photon sphere in Schwarzschild.
The peak height scales with the angular eigenvalue.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.peak (l : ℕ) (hl : 0 < l) {M r : ℝ} (hM : 0 < M)
  (hr : 2 * M < r) :
  have V :=
    PhyslibElectromagnetism.Curved.Angular.eigen l *
        (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r /
      r ^ 2;
  0 < V ∧
    V ≤ PhyslibElectromagnetism.Curved.Angular.eigen l / (27 * M ^ 2) ∧
      (V = PhyslibElectromagnetism.Curved.Angular.eigen l / (27 * M ^ 2) ↔ r = 3 * M)
```

Hypotheses:

- `hl : 0 < l`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Multipole.solution`

An exterior radial solution. Only pointwise C² regularity in the open
exterior is required.

```lean
def PhyslibElectromagnetism.Curved.Multipole.solution (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω : ℝ) : Prop
```

Definition:

```lean
def solution (M ω : ℝ) : Prop :=
  ∀ r, 2*M < r → ContDiffAt ℝ 2 m.R r ∧ radial l m (schwarzschild M) ω r = 0
```

### `PhyslibElectromagnetism.Curved.Multipole.samples`

A regular Maxwell sample at a non-node for every exterior radius.
The sample's time and latitude may depend on the radius.

```lean
def PhyslibElectromagnetism.Curved.Multipole.samples (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω : ℝ) : Prop
```

Definition:

```lean
def samples (M ω : ℝ) : Prop :=
  ∀ r, 2*M < r → ContDiffAt ℝ 2 m.R r ∧
    ∃ x, radius x = r ∧ x ∈ regular (schwarzschild M) ∧
      0 < Real.sin (polar x) ∧ m.T (x t₀) ≠ 0 ∧ factor l (polar x) ≠ 0 ∧
      deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀) ∧
      ∀ j, divergence (flux Radial.weight (ginvComp (schwarzschild M))
        (field (potential l m))) x j = 0
```

### `PhyslibElectromagnetism.Curved.Multipole.samples.solves`

Sampled Maxwell equations imply the radial ODE on the open exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.samples.solves {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ}
  (h : PhyslibElectromagnetism.Curved.Multipole.samples l m M ω) :
  PhyslibElectromagnetism.Curved.Multipole.solution l m M ω
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Multipole.samples l m M ω`

### `PhyslibElectromagnetism.Curved.Multipole.exterior_lapse`

Strictly positive exterior lapse factor in the Schwarzschild chart.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.exterior_lapse {M : ℝ} (hM : 0 < M) {r : ℝ}
  (hr : 2 * M < r) : 0 < (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Multipole.solution.momentum_diff`

Local regularity of the tortoise momentum, without extending through
the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.solution.momentum_diff {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ}
  (h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) (hM : 0 < M) {r : ℝ}
  (hr : 2 * M < r) :
  DifferentiableAt ℝ (m.momentum (GeneralRelativity.Metrics.Spherical.schwarzschild M)) r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Multipole.current_const`

The radial Wronskian is constant, including at nodes and at turning
points. Only the real potential and common frequency and degree enter.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.current_const {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ}
  {n : PhyslibElectromagnetism.Curved.Scattering.Mode} (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) {a b : ℝ} (ha : 2 * M < a)
  (hb : 2 * M < b) :
  m.current n (GeneralRelativity.Metrics.Spherical.schwarzschild M) a =
    m.current n (GeneralRelativity.Metrics.Spherical.schwarzschild M) b
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `ha : 2 * M < a`
- `hb : 2 * M < b`
