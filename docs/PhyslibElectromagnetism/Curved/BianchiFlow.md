# Well-posedness in the homogeneous sector

Module `PhyslibElectromagnetism.Curved.BianchiFlow`, source [`PhyslibElectromagnetism/Curved/BianchiFlow.lean`](../../../PhyslibElectromagnetism/Curved/BianchiFlow.lean).

The autonomous polynomial field has a flow on a common open interval
for every initial state in a ball. The Lipschitz constant in the initial
state is uniform in time. Baryon conservation prevents a finite solution
from reaching a zero scale factor, and the gas law preserves positivity
of internal energy. Only the initial data are subject to the physical
inequalities and Hamiltonian constraint.

### `PhyslibElectromagnetism.Curved.Bianchi.Evolves.cont`

Any solution is continuous at its evolution times.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Evolves.cont {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) : ContinuousAt f t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.Flow`

Flow on a data ball with a time interval independent of the initial
state in that ball. The norm on data is the maximum component norm.

```lean
structure PhyslibElectromagnetism.Curved.Bianchi.Flow (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) (t₀ : ℝ) : Type
```

Definition:

```lean
structure Flow (γ : ℝ) (x : State) (t₀ : ℝ) where
  radius : ℝ
  duration : ℝ
  control : ℝ≥0
  run : State → ℝ → State
  data_pos : 0 < radius
  time_pos : 0 < duration
  initial : ∀ y ∈ closedBall x radius, run y t₀ = y
  solves : ∀ y ∈ closedBall x radius, ∀ t ∈ Ioo (t₀-duration) (t₀+duration),
    Evolves γ (run y) t
  stability : ∀ t ∈ Ioo (t₀-duration) (t₀+duration),
    LipschitzOnWith control (fun y => run y t) (closedBall x radius)
```

### `PhyslibElectromagnetism.Curved.Bianchi.flow_exists`

Existence with uniform Lipschitz dependence on initial data,
from the Mathlib Picard–Lindelöf construction.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.flow_exists (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) (t₀ : ℝ) :
  Nonempty (PhyslibElectromagnetism.Curved.Bianchi.Flow γ x t₀)
```

### `PhyslibElectromagnetism.Curved.Bianchi.Flow.joint`

The solution map is jointly continuous in the initial state and time.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Flow.joint {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Flow γ x t₀) :
  ContinuousOn (Function.uncurry F.run)
    (Metric.closedBall x F.radius ×ˢ Set.Ioo (t₀ - F.duration) (t₀ + F.duration))
```

### `PhyslibElectromagnetism.Curved.Bianchi.unique`

Uniqueness holds on every common open interval, without assuming
that competing solutions remain inside the local construction ball.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.unique {γ a b t₀ : ℝ}
  {f g : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s)
  (hg : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ g s)
  (ht₀ : t₀ ∈ Set.Ioo a b) (he : f t₀ = g t₀) : Set.EqOn f g (Set.Ioo a b)
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`
- `hg : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ g s`
- `ht₀ : t₀ ∈ Set.Ioo a b`
- `he : f t₀ = g t₀`

### `PhyslibElectromagnetism.Curved.Bianchi.adiabatic`

The adiabatic constant UV^γ is conserved on any interval
with nonzero volume V.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.adiabatic {γ t a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s)
  (hv : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.volume (f s) ≠ 0)
  (h₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
  f t 5 * PhyslibElectromagnetism.Curved.Bianchi.volume (f t) ^ γ =
    f t₀ 5 * PhyslibElectromagnetism.Curved.Bianchi.volume (f t₀) ^ γ
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`
- `hv : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.volume (f s) ≠ 0`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `ht : t ∈ Set.Ioo a b`

### `PhyslibElectromagnetism.Curved.Bianchi.physical`

Positivity of all four physical variables propagates throughout
an arbitrary open interval on which the state solves the system.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.physical {γ t a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s)
  (h₀ : t₀ ∈ Set.Ioo a b) (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t₀))
  (ht : t ∈ Set.Ioo a b) : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t₀)`
- `ht : t ∈ Set.Ioo a b`

### `PhyslibElectromagnetism.Curved.Bianchi.admissible`

A family of constrained data with arbitrary signed magnetic field,
positive n and U, and strictly positive transverse expansion H.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.admissible {n U H : ℝ} (hn : 0 < n) (hU : 0 < U) (hH : 0 < H)
  (B : ℝ) :
  ∃ x,
    PhyslibElectromagnetism.Curved.Bianchi.Physical x ∧
      PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0 ∧
        x 2 = H ∧ x 4 = n ∧ x 5 = U ∧ x 6 = B
```

Hypotheses:

- `hn : 0 < n`
- `hU : 0 < U`
- `hH : 0 < H`
