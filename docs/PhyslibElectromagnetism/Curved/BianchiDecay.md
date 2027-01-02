# Focusing and dilution

Module `PhyslibElectromagnetism.Curved.BianchiDecay`, source [`PhyslibElectromagnetism/Curved/BianchiDecay.lean`](../../../PhyslibElectromagnetism/Curved/BianchiDecay.lean).

Integrate the Raychaudhuri inequality on the expanding branch. This
gives a finite bound on past duration in the chart and decay of the
expansion at late times. In particular, conserved baryon number implies
unbounded comoving volume in the global future flow.

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.focusing`

The focusing quantity 3/θ − t is nondecreasing when γ ≥ 1.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.focusing {γ a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (hγ : 1 ≤ γ) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)) :
  MonotoneOn (fun s => 3 * (PhyslibElectromagnetism.Curved.Bianchi.theta (f s))⁻¹ - s) (Set.Ioo a b)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `hγ : 1 ≤ γ`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)`

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.past_bound`

The expanding homogeneous solution cannot extend arbitrarily far
into the past with positive matter and regular metric coefficients.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.past_bound {γ a b t t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (hγ : 1 ≤ γ) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)) (ht : t ∈ Set.Ioo a b)
  (hle : t ≤ t₀) : t₀ - t < 3 * (PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀))⁻¹
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `hγ : 1 ≤ γ`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)`
- `ht : t ∈ Set.Ioo a b`
- `hle : t ≤ t₀`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.decay`

The expansion decays at least as fast as the vacuum comparison
solution with the same initial expansion.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.decay {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) (ht : t₀ ≤ t) :
  PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x t) ≤
    3 / (t - t₀ + 3 * (PhyslibElectromagnetism.Curved.Bianchi.theta x)⁻¹)
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.theta_zero`

Future expansion tends to zero.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.theta_zero {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto (fun s => PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s)) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.conserved`

Baryon number and magnetic flux retain their initial values for all
future proper times.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.conserved {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) (ht : t₀ ≤ t) :
  PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x t) * F.run x t 4 =
      PhyslibElectromagnetism.Curved.Bianchi.volume x * x 4 ∧
    F.run x t 0 ^ 2 * F.run x t 6 = x 0 ^ 2 * x 6
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Physical.volume_pos`

Positive proper volume at every physical state.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Physical.volume_pos
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Physical x) :
  0 < PhyslibElectromagnetism.Curved.Bianchi.volume x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Physical x`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.volume_infinite`

The comoving volume diverges as proper time tends to infinity.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.volume_infinite {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto (fun s => PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x s)) Filter.atTop
    Filter.atTop
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
