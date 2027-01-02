# Local canonical equations and horizon coordinates

Module `PhyslibElectromagnetism.Curved.Canonical`, source [`PhyslibElectromagnetism/Curved/Canonical.lean`](../../../PhyslibElectromagnetism/Curved/Canonical.lean).

The regularity assumptions are local to an ordinary stationary chart.
The angular and radial first integrals and the logarithmic V rate
are consequences of the original, unseparated Hamilton equations.

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data`

Functions in a local stationary Hamilton chart. The time,
azimuthal momentum and charge signs agree with Orbits.ham.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data : Type
```

Definition:

```lean
structure Data where
  E : ℝ
  L : ℝ
  q : ℝ
  μ : ℝ
  time : ℝ → ℝ
  pr : ℝ → ℝ
  θ : ℝ → ℝ
  pθ : ℝ → ℝ
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data.integrals`

Add the separation constant determined from the polar equations.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data.integrals
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (C : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.Integrals
```

Definition:

```lean
def Data.integrals (C : ℝ) : Integrals := ⟨d.E,d.L,d.q,d.μ,C⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.At`

Local Hamilton equations in an ordinary chart. Only the definition
of K and w, not their evolution, is part of the hypotheses.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Canonical.At
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (M a Q t : ℝ) (r j w K : ℝ → ℝ) : Prop
```

Definition:

```lean
structure At (M a Q t : ℝ) (r j w K : ℝ → ℝ) : Prop where
  shell : (d.integrals (K t)).ShellAt M a Q (r t) (d.pr t) (d.θ t) (d.pθ t)
  clock : j t = (Orbits.sigma a (r t) (d.θ t))⁻¹
  radial : w =ᶠ[𝓝 t] fun u => delta M a Q (r u) * d.pr u
  polar : K =ᶠ[𝓝 t] fun u => Orbits.carter a d.E d.L d.μ (d.θ u) (d.pθ u)
  time : HasDerivAt d.time (-deriv (fun e =>
    Orbits.ham M a Q d.q e d.L (r t) (d.pr t) (d.θ t) (d.pθ t)) d.E / 2) t
  position : HasDerivAt r (deriv (fun p =>
    Orbits.ham M a Q d.q d.E d.L (r t) p (d.θ t) (d.pθ t)) (d.pr t) / 2) t
  momentum : HasDerivAt d.pr (-deriv (fun s =>
    Orbits.ham M a Q d.q d.E d.L s (d.pr t) (d.θ t) (d.pθ t)) (r t) / 2) t
  latitude : HasDerivAt d.θ (deriv (Orbits.ham M a Q d.q d.E d.L (r t) (d.pr t) (d.θ t))
    (d.pθ t) / 2) t
  polarMom : HasDerivAt d.pθ (-deriv (fun θ =>
    Orbits.ham M a Q d.q d.E d.L (r t) (d.pr t) θ (d.pθ t)) (d.θ t) / 2) t
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.carter`

The full polar Hamilton equations give zero Carter derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.carter {M a Q t : ℝ} {r j w K : ℝ → ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K) : HasDerivAt K 0 t
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.nonnegative`

Positivity even without a strictly positive polar kinetic term.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.nonnegative {M a Q t : ℝ} {r j w K : ℝ → ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K) (hm : 0 ≤ d.μ) :
  0 ≤ K t
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K`
- `hm : 0 ≤ d.μ`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.evolve`

All three radial identities in affine time.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.evolve {M a Q t : ℝ} {r j w K : ℝ → ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K) :
  HasDerivAt r (j t * w t) t ∧
    HasDerivAt w (j t * (d.integrals (K t)).accel M a Q (r t)) t ∧
      w t ^ 2 = (d.integrals (K t)).R M a Q (r t)
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Exponential`

A local chart identity for V. The base point of the radial
integral can be changed by a constant shift of the time origin.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Canonical.Exponential
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (M a Q h t : ℝ) (r V : ℝ → ℝ) : Prop
```

Definition:

```lean
def Exponential (d : Data) (M a Q h t : ℝ) (r V : ℝ → ℝ) :=
  ∃ C : ℝ, (fun u => Real.log (V u)) =ᶠ[𝓝 t] fun u =>
    C + Integrals.κ M a h * (d.time u +
      Ingoing.primitive M a Q (r t) (Ingoing.numerator a V₀) (r u))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.speed`

Differentiate the actual integrated coordinate change, using the
Hamilton equations for the time and radial coordinates.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.At.speed {M a Q h t : ℝ} {r j w K : ℝ → ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {V : ℝ → ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K)
  (he : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Exponential d M a Q h t r V)
  (hv : DifferentiableAt ℝ V t) (hn : V t ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.logRate V t =
    (d.integrals (K t)).speed M a Q h (r t) (j t) (w t)
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.At d M a Q t r j w K`
- `he : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Exponential d M a Q h t r V`
- `hv : DifferentiableAt ℝ V t`
- `hn : V t ≠ 0`
