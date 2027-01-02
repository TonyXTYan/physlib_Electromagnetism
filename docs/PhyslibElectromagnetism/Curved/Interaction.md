# Regular Schwarzschild scattering equations on a compact interval

Module `PhyslibElectromagnetism.Curved.Interaction`, source [`PhyslibElectromagnetism/Curved/Interaction.lean`](../../../PhyslibElectromagnetism/Curved/Interaction.lean).

Use geometric units G = c = 1. For a real electromagnetic multipole
write R = a cos θ + b sin θ and f R′/ω = −a sin θ + b cos θ, with
θ = ω(r + 2M log(r−2M)). The logarithm uses fixed reference length
one. The two real coefficients evolve without a 1/f pole. The change
z = √(r−2M)/(1+√(r−2M)) also makes the remaining oscillatory field
continuous at the horizon and infinity. Values assigned to the phase
at the singular endpoints are immaterial.

### `PhyslibElectromagnetism.Curved.Interaction.compact`

Compactified exterior radius.

```lean
def PhyslibElectromagnetism.Curved.Interaction.compact (M r : ℝ) : ℝ
```

Definition:

```lean
def compact (M r : ℝ) : ℝ := Real.sqrt (r-2*M) / (1+Real.sqrt (r-2*M))
```

### `PhyslibElectromagnetism.Curved.Interaction.exterior`

Exterior radius in terms of the compact parameter 0 < z < 1.

```lean
def PhyslibElectromagnetism.Curved.Interaction.exterior (M z : ℝ) : ℝ
```

Definition:

```lean
def exterior (M z : ℝ) : ℝ := 2*M + (z / (1-z))^2
```

### `PhyslibElectromagnetism.Curved.Interaction.phase`

Free-wave phase in tortoise radius.

```lean
def PhyslibElectromagnetism.Curved.Interaction.phase (M ω r : ℝ) : ℝ
```

Definition:

```lean
def phase (M ω r : ℝ) : ℝ := ω * (r + 2*M * Real.log (r-2*M))
```

### `PhyslibElectromagnetism.Curved.Interaction.position`

Radial position from a pair of real free-wave coefficients.

```lean
def PhyslibElectromagnetism.Curved.Interaction.position (θ : ℝ) (x : ℝ × ℝ) : ℝ
```

Definition:

```lean
def position (θ : ℝ) (x : ℝ × ℝ) := x.1 * Real.cos θ + x.2 * Real.sin θ
```

### `PhyslibElectromagnetism.Curved.Interaction.speed`

Tortoise momentum divided by frequency.

```lean
def PhyslibElectromagnetism.Curved.Interaction.speed (θ : ℝ) (x : ℝ × ℝ) : ℝ
```

Definition:

```lean
def speed (θ : ℝ) (x : ℝ × ℝ) := -x.1 * Real.sin θ + x.2 * Real.cos θ
```

### `PhyslibElectromagnetism.Curved.Interaction.coupling`

Coefficient of the potential in the compact equation. In the open
interval this is (ℓ(ℓ+1)/ω) r⁻² dr/dz.

```lean
def PhyslibElectromagnetism.Curved.Interaction.coupling (l : ℕ) (M ω z : ℝ) : ℝ
```

Definition:

```lean
def coupling (l : ℕ) (M ω z : ℝ) : ℝ :=
  eigen l / ω * (2*z*(1-z)) / (2*M*(1-z)^2 + z^2)^2
```

### `PhyslibElectromagnetism.Curved.Interaction.drift`

Linear evolution of the real coefficients after the free rotation.

```lean
def PhyslibElectromagnetism.Curved.Interaction.drift (θ k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def drift (θ k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.sin θ * k * position θ x, Real.cos θ * k * position θ x)
```

### `PhyslibElectromagnetism.Curved.Interaction.generator`

Vector field in the compact radial coordinate.

```lean
def PhyslibElectromagnetism.Curved.Interaction.generator (l : ℕ) (M ω z : ℝ) (x : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def generator (l : ℕ) (M ω z : ℝ) := drift (phase M ω (exterior M z)) (coupling l M ω z)
```

### `PhyslibElectromagnetism.Curved.Interaction.trajectory`

A normalised solution on the closed compact interval.

```lean
def PhyslibElectromagnetism.Curved.Interaction.trajectory (l : ℕ) (M ω : ℝ) (x : ℝ × ℝ)
  (q : ℝ → ℝ × ℝ) : Prop
```

Definition:

```lean
def trajectory (l : ℕ) (M ω : ℝ) (x : ℝ × ℝ) (q : ℝ → ℝ × ℝ) : Prop :=
  q 0 = x ∧ ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt q (generator l M ω z (q z)) z
```

### `PhyslibElectromagnetism.Curved.Interaction.generator_continuous`

The oscillatory phase itself has no endpoint limits, but the linear
system extends continuously to both endpoints.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.generator_continuous {M : ℝ} (hM : 0 < M) (l : ℕ) (ω : ℝ)
  (x : ℝ × ℝ) : Continuous fun z => PhyslibElectromagnetism.Curved.Interaction.generator l M ω z x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory_exists`

Every prescribed horizon coefficient pair produces a solution all
the way to infinity, for arbitrary degree and nonzero frequency.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory_exists {M : ℝ} (hM : 0 < M) (l : ℕ) (ω : ℝ)
  (x : ℝ × ℝ) : ∃ q, PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.unique`

The solution in compact coordinates is unique on the closed
interval, including both asymptotic coefficient pairs.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.unique {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  {p : ℝ → ℝ × ℝ} (g : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x p) :
  Set.EqOn q p (Set.Icc 0 1)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `g : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x p`
