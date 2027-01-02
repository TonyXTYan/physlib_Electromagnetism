# Expansion and continuation bounds

Module `PhyslibElectromagnetism.Curved.BianchiBounds`, source [`PhyslibElectromagnetism/Curved/BianchiBounds.lean`](../../../PhyslibElectromagnetism/Curved/BianchiBounds.lean).

For nonnegative gas pressure, Raychaudhuri gives a decreasing expansion.
The constraint excludes a change of sign. Thus on the expanding branch
the initial expansion controls both Hubble rates, both energy densities
and the magnetic field. The two scale factors then satisfy a Grönwall
bound on each finite future interval.

### `PhyslibElectromagnetism.Curved.Bianchi.theta_sq`

The Hamiltonian constraint written as a sum of nonnegative terms.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.theta_sq {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0) :
  PhyslibElectromagnetism.Curved.Bianchi.theta x ^ 2 =
    2 * x 2 ^ 2 + x 3 ^ 2 + 16 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.energy x +
      2 * x 6 ^ 2
```

Hypotheses:

- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0`

### `PhyslibElectromagnetism.Curved.Bianchi.raychaudhuri`

Raychaudhuri equation with the gas and magnetic contributions separate.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.raychaudhuri {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t)
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint (f t) = 0) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Bianchi.theta (f s))
    (-(2 * f t 2 ^ 2 + f t 3 ^ 2 +
          4 * Real.pi *
            (PhyslibElectromagnetism.Curved.Bianchi.energy (f t) +
              3 * PhyslibElectromagnetism.Curved.Bianchi.pressure γ (f t)) +
        f t 6 ^ 2))
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`
- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint (f t) = 0`

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.expanding`

A solution cannot cease expanding on its interval of regularity.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.expanding {γ t a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)) (ht : t ∈ Set.Ioo a b) :
  0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)`
- `ht : t ∈ Set.Ioo a b`

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.antitone`

Expansion is nonincreasing in proper time for γ ≥ 1.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.antitone {γ a b : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (hγ : 1 ≤ γ) :
  AntitoneOn (fun s => PhyslibElectromagnetism.Curved.Bianchi.theta (f s)) (Set.Ioo a b)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `hγ : 1 ≤ γ`

### `PhyslibElectromagnetism.Curved.Bianchi.control`

Algebraic control of the dynamic variables in terms of the expansion.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.control {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x)
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta x) :
  |x 2| ≤ PhyslibElectromagnetism.Curved.Bianchi.theta x ∧
    |x 3| ≤ PhyslibElectromagnetism.Curved.Bianchi.theta x ∧
      |x 6| ≤ PhyslibElectromagnetism.Curved.Bianchi.theta x ∧
        x 4 ≤ PhyslibElectromagnetism.Curved.Bianchi.theta x ^ 2 ∧
          x 5 ≤ PhyslibElectromagnetism.Curved.Bianchi.theta x ^ 2
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x`
- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta x`

### `PhyslibElectromagnetism.Curved.Bianchi.boundAt`

Uniform norm bound in terms of the initial state and elapsed time.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.boundAt (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (L : ℝ) : ℝ
```

Definition:

```lean
def boundAt (x : State) (L : ℝ) :=
  (x 0 + x 1) * Real.exp (theta x * L) + theta x + theta x ^ 2
```

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.bound`

No component can blow up at finite future proper time in an expanding
solution with γ ≥ 1.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.bound {γ t a b t₀ T : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (hγ : 1 ≤ γ) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)) (ht : t ∈ Set.Ioo a b)
  (hle : t₀ ≤ t) (hT : t ≤ T) :
  ‖f t‖ ≤ PhyslibElectromagnetism.Curved.Bianchi.boundAt (f t₀) (T - t₀)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `hγ : 1 ≤ γ`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)`
- `ht : t ∈ Set.Ioo a b`
- `hle : t₀ ≤ t`
- `hT : t ≤ T`
