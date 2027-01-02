# Affine bounds from the Kerr–Newman mass shell

Module `PhyslibElectromagnetism.Curved.RadialEnd`, source [`PhyslibElectromagnetism/Curved/RadialEnd.lean`](../../../PhyslibElectromagnetism/Curved/RadialEnd.lean).

We retain charge in the separated equations. For a neutral particle
these are the timelike or null geodesic integrals. The first-order
equation for the radial momentum has no division by Δ or a radial
velocity. The bounds are independent of the sign of r and do not
require an initial upper bound on radius.

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals`

Conserved data for a test particle. The entries are canonical
energy and azimuthal angular momentum, particle charge, squared mass
and Carter's separation constant in the convention of Orbits.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Integrals : Type
```

Definition:

```lean
structure Integrals where
  E : ℝ
  L : ℝ
  q : ℝ
  μ : ℝ
  K : ℝ
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.P`

Radial momentum shift P with the minimal electromagnetic coupling.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.P
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (a Q r : ℝ) : ℝ
```

Definition:

```lean
def P (a Q r : ℝ) := Orbits.radial a Q g.q g.E g.L r
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.R`

The radial potential R giving the squared Mino velocity.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.R
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q r : ℝ) : ℝ
```

Definition:

```lean
def R (M a Q r : ℝ) := g.P a Q r ^ 2 - delta M a Q r * (g.μ*r^2+g.K)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.accel`

Half the derivative of R, the acceleration in Mino time.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.accel
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q r : ℝ) : ℝ
```

Definition:

```lean
def accel (M a Q r : ℝ) :=
  g.P a Q r * (2*g.E*r - g.q*Q) - (r-M)*(g.μ*r^2+g.K) - delta M a Q r * g.μ*r
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.derivative`

Differentiation of the quartic, valid even at a root.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.derivative
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q r : ℝ) :
  HasDerivAt (g.R M a Q) (2 * g.accel M a Q r) r
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.horizon`

The horizon value of R is a perfect square.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.horizon {M a Q h : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals)
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) : g.R M a Q h = g.P a Q h ^ 2
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.shell`

The charged Hamiltonian implies this radial equation in any
regular Boyer–Lindquist patch.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.shell {M a Q : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) {θ p r pr : ℝ} (hs : Real.sin θ ≠ 0)
  (hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0)
  (hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L r pr θ p = -g.μ)
  (hc : PhyslibElectromagnetism.Curved.Orbits.carter a g.E g.L g.μ θ p = g.K) :
  (PhyslibElectromagnetism.Curved.Rotating.delta M a Q r * pr) ^ 2 = g.R M a Q r
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
- `hS : PhyslibElectromagnetism.Curved.Orbits.sigma a r θ ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Orbits.delta M a Q r ≠ 0`
- `hm : PhyslibElectromagnetism.Curved.Orbits.ham M a Q g.q g.E g.L r pr θ p = -g.μ`
- `hc : PhyslibElectromagnetism.Curved.Orbits.carter a g.E g.L g.μ θ p = g.K`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.speed_bound`

When the reciprocal j of Σ stays bounded, the affine radial
speed jw is bounded uniformly over all radii satisfying the shell.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.speed_bound
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q C : ℝ) :
  ∃ B, ∀ (r j w : ℝ), 0 ≤ j → j ≤ C → j * r ^ 2 ≤ 1 → w ^ 2 = g.R M a Q r → |j * w| ≤ B
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion`

Separated radial evolution in affine time, with w = Σ dr/dτ and
j = 1/Σ. The last two inequalities follow from |cos θ| ≤ 1.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q T : ℝ) (r j w : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Motion (M a Q T : ℝ) (r j w : ℝ → ℝ) : Prop where
  radius : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (j t * w t) t
  momentum : ∀ᶠ t in 𝓝[<] T, HasDerivAt w (j t * g.accel M a Q (r t)) t
  energy : ∀ᶠ t in 𝓝[<] T, w t ^ 2 = g.R M a Q (r t)
  positive : ∀ᶠ t in 𝓝[<] T, 0 < j t
  lower : ∀ᶠ t in 𝓝[<] T, j t * r t ^ 2 ≤ 1
  upper : ∀ᶠ t in 𝓝[<] T, 1 ≤ j t * (r t ^ 2 + a^2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion.limits`

A finite limit of 1/Σ gives a finite limiting radius and momentum.
In particular the reciprocal cannot tend to zero in finite affine time.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion.limits {M a Q : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {T : ℝ} {r j w : ℝ → ℝ} {c : ℝ}
  (m : g.Motion M a Q T r j w) (hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds c)) :
  ∃ b l,
    Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds b) ∧
      Filter.Tendsto w (nhdsWithin T (Set.Iio T)) (nhds l) ∧ 0 < c ∧ l ^ 2 = g.R M a Q b
```

Hypotheses:

- `m : g.Motion M a Q T r j w`
- `hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds c)`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.critical`

At a critical simple horizon the radial momentum has a nonzero
limiting derivative. This includes timelike orbits at any positive
root, and null orbits of positive Carter constant.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.critical {M a Q h : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (hp : g.P a Q h = 0)
  (hk : g.μ * h ^ 2 + g.K ≠ 0) : g.accel M a Q h ≠ 0
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hp : g.P a Q h = 0`
- `hk : g.μ * h ^ 2 + g.K ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion.off`

Neither a transverse crossing nor a critical turn permits
infinitely many late returns to the limiting simple horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.Motion.off {M a Q h : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {T : ℝ} {r j w : ℝ → ℝ} {c : ℝ}
  (m : g.Motion M a Q T r j w) (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hk : g.μ * h ^ 2 + g.K ≠ 0) (hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds c))
  (hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds h)) :
  ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ h
```

Hypotheses:

- `m : g.Motion M a Q T r j w`
- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hk : g.μ * h ^ 2 + g.K ≠ 0`
- `hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds c)`
- `hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds h)`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.timelike`

The nondegeneracy hypothesis used for a turn is automatic for
positive mass squared, nonnegative Carter constant and positive root.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.timelike {h : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (hm : 0 < g.μ) (hk : 0 ≤ g.K)
  (hh : 0 < h) : g.μ * h ^ 2 + g.K ≠ 0
```

Hypotheses:

- `hm : 0 < g.μ`
- `hk : 0 ≤ g.K`
- `hh : 0 < h`
