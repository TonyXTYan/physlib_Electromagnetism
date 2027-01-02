# Global future flow and continuous dependence

Module `PhyslibElectromagnetism.Curved.BianchiFuture`, source [`PhyslibElectromagnetism/Curved/BianchiFuture.lean`](../../../PhyslibElectromagnetism/Curved/BianchiFuture.lean).

The physical expanding constraint surface is invariant. Uniqueness
gives the composition law and independence from choices of local
extension. On every bounded set of data the global flow is Lipschitz
in the initial state, uniformly on any bounded future interval. The
constants may depend on the interval and the data bound.

### `PhyslibElectromagnetism.Curved.Bianchi.expandingData`

Physical expanding initial data on the Hamiltonian constraint surface.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.expandingData :
  Set PhyslibElectromagnetism.Curved.Bianchi.State
```

Definition:

```lean
def expandingData : Set State := {x | Physical x ∧ constraint x = 0 ∧ 0 < theta x}
```

### `PhyslibElectromagnetism.Curved.Bianchi.Future`

A family of global classical solutions, one per expanding initial state.

```lean
structure PhyslibElectromagnetism.Curved.Bianchi.Future (γ t₀ : ℝ) : Type
```

Definition:

```lean
structure Future (γ t₀ : ℝ) where
  run : State → ℝ → State
  initial : ∀ x ∈ expandingData, run x t₀ = x
  solves : ∀ x ∈ expandingData, ∃ a < t₀, ∀ T > t₀, Solution γ (run x) a T
```

### `PhyslibElectromagnetism.Curved.Bianchi.future_exists`

Nonnegative pressure suffices for existence of a global future flow.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.future_exists {γ : ℝ} (hγ : 1 ≤ γ) (t₀ : ℝ) :
  Nonempty (PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
```

Hypotheses:

- `hγ : 1 ≤ γ`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.invariant`

The global flow retains the expanding physical constraint surface.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.invariant {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) (ht : t₀ ≤ t) :
  F.run x t ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.evolves`

The initial slice and every later slice have a full derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.evolves {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) (ht : t₀ ≤ t) :
  PhyslibElectromagnetism.Curved.Bianchi.Evolves γ (F.run x) t
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.agrees`

A classical solution with these data necessarily agrees with the
global evolution while they coexist.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.agrees {γ a b t t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData)
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : f t₀ = x) (ht : t ∈ Set.Ioo a b) (hle : t₀ ≤ t) : F.run x t = f t
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : f t₀ = x`
- `ht : t ∈ Set.Ioo a b`
- `hle : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.compose`

The semigroup law in elapsed proper time.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.compose {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) {s : ℝ} (hs : 0 ≤ s)
  (ht : t₀ ≤ t) : F.run (F.run x (t₀ + s)) t = F.run x (t + s)
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `hs : 0 ≤ s`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.stability`

Uniform Lipschitz dependence on the initial state over a finite time
interval. The radius R may be arbitrarily large.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.stability {γ t₀ : ℝ}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ) (R T : ℝ) :
  ∃ C,
    ∀ t ∈ Set.Icc t₀ T,
      LipschitzOnWith C (fun x => F.run x t)
        (PhyslibElectromagnetism.Curved.Bianchi.expandingData ∩ Metric.closedBall 0 R)
```

Hypotheses:

- `hγ : 1 ≤ γ`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.joint`

Joint continuity in data and time over bounded sets and finite horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.joint {γ t₀ : ℝ}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ) (R T : ℝ) :
  ContinuousOn (Function.uncurry F.run)
    ((PhyslibElectromagnetism.Curved.Bianchi.expandingData ∩ Metric.closedBall 0 R) ×ˢ Set.Icc t₀ T)
```

Hypotheses:

- `hγ : 1 ≤ γ`
