# Future isotropisation

Module `PhyslibElectromagnetism.Curved.BianchiIsotropy`, source [`PhyslibElectromagnetism/Curved/BianchiIsotropy.lean`](../../../PhyslibElectromagnetism/Curved/BianchiIsotropy.lean).

The expansion-rate difference obeys a damped equation forced by the
magnetic stress. Frozen flux supplies an exact cancellation in the
weighted sum of squared shear and field strength. Its monotonicity
proves a quantitative inverse-volume bound and late-time decay of
both quantities relative to the expansion.

### `PhyslibElectromagnetism.Curved.Bianchi.expanding_admissible`

Every positive transverse expansion rate and pair of positive
densities are compatible with expanding constrained data for either
sign of the field. The axial expansion is determined by the constraint.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.expanding_admissible {n U H : ℝ} (hn : 0 < n) (hU : 0 < U)
  (hH : 0 < H) (B : ℝ) :
  ∃ x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData, x 2 = H ∧ x 4 = n ∧ x 5 = U ∧ x 6 = B
```

Hypotheses:

- `hn : 0 < n`
- `hU : 0 < U`
- `hH : 0 < H`

### `PhyslibElectromagnetism.Curved.Bianchi.anisotropy`

Squared difference of expansion rates plus three times the squared
magnetic field strength. It vanishes exactly for unmagnetised isotropic
expansion.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.anisotropy
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def anisotropy (x : State) := (x 2 - x 3) ^ 2 + 3 * x 6 ^ 2
```

### `PhyslibElectromagnetism.Curved.Bianchi.theta_split`

Positive fluid density separates the anisotropic contribution
from total squared expansion.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.theta_split
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0) :
  PhyslibElectromagnetism.Curved.Bianchi.theta x ^ 2 =
    PhyslibElectromagnetism.Curved.Bianchi.anisotropy x +
      24 * Real.pi * PhyslibElectromagnetism.Curved.Bianchi.energy x
```

Hypotheses:

- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0`

### `PhyslibElectromagnetism.Curved.Bianchi.shear_rate`

Magnetic forcing of the expansion-rate difference.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.shear_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => f s 2 - f s 3)
    (-PhyslibElectromagnetism.Curved.Bianchi.theta (f t) * (f t 2 - f t 3) + 2 * f t 6 ^ 2) t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.dissipation`

Weighting the anisotropy by V^(4/3) cancels the magnetic terms
in the derivative. Only the shear term survives.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.dissipation {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t)
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)) :
  HasDerivAt
    (fun s =>
      PhyslibElectromagnetism.Curved.Bianchi.volume (f s) ^ (4 / 3) *
        PhyslibElectromagnetism.Curved.Bianchi.anisotropy (f s))
    (-(2 / 3) * PhyslibElectromagnetism.Curved.Bianchi.theta (f t) *
        PhyslibElectromagnetism.Curved.Bianchi.volume (f t) ^ (4 / 3) *
      (f t 2 - f t 3) ^ 2)
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`
- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)`

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.dissipates`

The weighted anisotropy is nonincreasing on every expanding solution.
The sign of the pressure plays no role in the cancellation.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.dissipates {γ a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) (h₀ : t₀ ∈ Set.Ioo a b)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)) :
  AntitoneOn
    (fun s =>
      PhyslibElectromagnetism.Curved.Bianchi.volume (f s) ^ (4 / 3) *
        PhyslibElectromagnetism.Curved.Bianchi.anisotropy (f s))
    (Set.Ioo a b)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta (f t₀)`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.dilution`

Quantitative dilution of shear and magnetic energy per baryon.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.dilution {γ t t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) (ht : t₀ ≤ t) :
  PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x t) *
      PhyslibElectromagnetism.Curved.Bianchi.anisotropy (F.run x t) ≤
    PhyslibElectromagnetism.Curved.Bianchi.volume x ^ (4 / 3) *
        PhyslibElectromagnetism.Curved.Bianchi.anisotropy x /
      PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x t) ^ (1 / 3)
```

Hypotheses:

- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
- `ht : t₀ ≤ t`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.anisotropy_zero`

The anisotropy decays faster than inverse volume.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.anisotropy_zero {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto
    (fun s =>
      PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x s) *
        PhyslibElectromagnetism.Curved.Bianchi.anisotropy (F.run x s))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.relative_zero`

The anisotropy becomes negligible relative to squared expansion.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.relative_zero {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto
    (fun s =>
      PhyslibElectromagnetism.Curved.Bianchi.anisotropy (F.run x s) /
        PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s) ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.field_zero`

Signed magnetic strength becomes negligible relative to expansion.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.field_zero {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto (fun s => F.run x s 6 / PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.isotropises`

Both Hubble rates approach one third of the total expansion in
relative terms, even for large initial anisotropy and signed field.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.isotropises {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto (fun s => F.run x s 2 / PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s))
      Filter.atTop (nhds (1 / 3)) ∧
    Filter.Tendsto (fun s => F.run x s 3 / PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s))
      Filter.atTop (nhds (1 / 3))
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`

### `PhyslibElectromagnetism.Curved.Bianchi.Future.expansion_limit`

The limit of Vθ² is 24π times the conserved rest mass per coordinate
cell. For pressureless gas (γ = 1) the internal energy per cell also
persists, so its initial value enters this mass.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Future.expansion_limit {γ t₀ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Future γ t₀) (hγ : 1 ≤ γ)
  (hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData) :
  Filter.Tendsto
    (fun s =>
      PhyslibElectromagnetism.Curved.Bianchi.volume (F.run x s) *
        PhyslibElectromagnetism.Curved.Bianchi.theta (F.run x s) ^ 2)
    Filter.atTop
    (nhds
      (24 * Real.pi *
        (PhyslibElectromagnetism.Curved.Bianchi.volume x * x 4 +
          if γ = 1 then PhyslibElectromagnetism.Curved.Bianchi.volume x * x 5 else 0)))
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hx : x ∈ PhyslibElectromagnetism.Curved.Bianchi.expandingData`
