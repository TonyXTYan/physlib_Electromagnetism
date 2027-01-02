# Associated Legendre functions and real azimuthal harmonics

Module `PhyslibElectromagnetism.Curved.Associated`, source [`PhyslibElectromagnetism/Curved/Associated.lean`](../../../PhyslibElectromagnetism/Curved/Associated.lean).

The recurrence in Angular supplies the axisymmetric scalar and its
weighted derivative. Raise the azimuthal order by one at a time and
verify the two derivative identities for every order. This gives both
real angular phases, without choosing a complex square root or a
normalisation of the spherical harmonics. Work on 0 < θ < π, or
more generally away from sin θ = 0. Angles are in radians.

### `PhyslibElectromagnetism.Curved.Angular.step`

Order raising on pairs of functions (P, sin θ ∂θP).

```lean
def PhyslibElectromagnetism.Curved.Angular.step (l k : ℕ) (v : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ)
```

Definition:

```lean
def step (l k : ℕ) (v : (ℝ → ℝ) × (ℝ → ℝ)) :=
  let P (θ : ℝ) := (v.2 θ - k * cos θ * v.1 θ) / sin θ
  (P, fun θ => -((k : ℝ)+1)*cos θ*P θ + (eigen k - eigen l)*sin θ*v.1 θ)
```

### `PhyslibElectromagnetism.Curved.Angular.associated`

Associated Legendre function and its weighted polar derivative,
with the Condon–Shortley phase.

```lean
def PhyslibElectromagnetism.Curved.Angular.associated (l : ℕ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
```

Definition:

```lean
def associated (l : ℕ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun θ => legendre l (cos θ), fun θ => -profile l θ)
  | k+1 => step l k (associated l k)
```

### `PhyslibElectromagnetism.Curved.Angular.P`

Pₗᵏ(cos θ), scalar part of the real spherical harmonic.

```lean
def PhyslibElectromagnetism.Curved.Angular.P (l k : ℕ) : ℝ → ℝ
```

Definition:

```lean
def P (l k : ℕ) := (associated l k).1
```

### `PhyslibElectromagnetism.Curved.Angular.Q`

sin θ ∂θ Pₗᵏ(cos θ), regular on the polar chart.

```lean
def PhyslibElectromagnetism.Curved.Angular.Q (l k : ℕ) : ℝ → ℝ
```

Definition:

```lean
def Q (l k : ℕ) := (associated l k).2
```

### `PhyslibElectromagnetism.Curved.Angular.raise_p`

The raising operator on the first component.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raise_p (l k : ℕ) (θ : ℝ) :
  PhyslibElectromagnetism.Curved.Angular.P l (k + 1) θ =
    (PhyslibElectromagnetism.Curved.Angular.Q l k θ -
        ↑k * Real.cos θ * PhyslibElectromagnetism.Curved.Angular.P l k θ) /
      Real.sin θ
```

### `PhyslibElectromagnetism.Curved.Angular.raise_q`

Its companion identity on the weighted derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raise_q (l k : ℕ) (θ : ℝ) :
  PhyslibElectromagnetism.Curved.Angular.Q l (k + 1) θ =
    -(↑k + 1) * Real.cos θ * PhyslibElectromagnetism.Curved.Angular.P l (k + 1) θ +
      (PhyslibElectromagnetism.Curved.Angular.eigen k -
            PhyslibElectromagnetism.Curved.Angular.eigen l) *
          Real.sin θ *
        PhyslibElectromagnetism.Curved.Angular.P l k θ
```

### `PhyslibElectromagnetism.Curved.Angular.assoc_smooth`

Every order is smooth away from the polar axes.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.assoc_smooth (l k : ℕ) {θ : ℝ} (n : ℕ)
  (hs : Real.sin θ ≠ 0) :
  ContDiffAt ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.P l k) θ ∧
    ContDiffAt ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.Q l k) θ
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`

### `PhyslibElectromagnetism.Curved.Angular.assoc_system`

Associated Legendre's equation written as a pair of first derivatives.
The azimuthal term k²/sin θ will cancel against the φ derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.assoc_system (l k : ℕ) {θ : ℝ} (hs : Real.sin θ ≠ 0) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Angular.P l k)
      (PhyslibElectromagnetism.Curved.Angular.Q l k θ / Real.sin θ) θ ∧
    HasDerivAt (PhyslibElectromagnetism.Curved.Angular.Q l k)
      ((↑k ^ 2 / Real.sin θ - PhyslibElectromagnetism.Curved.Angular.eigen l * Real.sin θ) *
        PhyslibElectromagnetism.Curved.Angular.P l k θ)
      θ
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`

### `PhyslibElectromagnetism.Curved.Angular.assoc_nonzero`

Every allowed azimuthal order is genuinely nonzero on the regular
chart, even though particular latitudes may be nodes.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.assoc_nonzero (l k : ℕ) (hk : k ≤ l) :
  ∃ θ ∈ Set.Ioo 0 Real.pi, PhyslibElectromagnetism.Curved.Angular.P l k θ ≠ 0
```

Hypotheses:

- `hk : k ≤ l`

### `PhyslibElectromagnetism.Curved.Angular.phase`

Azimuthal sinusoid of order k and arbitrary phase.

```lean
def PhyslibElectromagnetism.Curved.Angular.phase (k : ℕ) («δ» φ : ℝ) : ℝ
```

Definition:

```lean
def phase (k : ℕ) (δ φ : ℝ) := cos (k*φ+δ)
```

### `PhyslibElectromagnetism.Curved.Angular.slope`

First azimuthal derivative.

```lean
def PhyslibElectromagnetism.Curved.Angular.slope (k : ℕ) («δ» φ : ℝ) : ℝ
```

Definition:

```lean
def slope (k : ℕ) (δ φ : ℝ) := -(k : ℝ)*sin (k*φ+δ)
```

### `PhyslibElectromagnetism.Curved.Angular.phase_system`

The azimuthal phase obeys the real harmonic equation with eigenvalue k².

```lean
theorem PhyslibElectromagnetism.Curved.Angular.phase_system (k : ℕ) («δ» φ : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Angular.phase k «δ»)
      (PhyslibElectromagnetism.Curved.Angular.slope k «δ» φ) φ ∧
    HasDerivAt (PhyslibElectromagnetism.Curved.Angular.slope k «δ»)
      (-↑k ^ 2 * PhyslibElectromagnetism.Curved.Angular.phase k «δ» φ) φ
```

### `PhyslibElectromagnetism.Curved.Angular.phase_smooth`

Both angular phases are smooth.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.phase_smooth (k : ℕ) («δ» : ℝ) (n : ℕ) :
  ContDiff ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.phase k «δ») ∧
    ContDiff ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.slope k «δ»)
```
