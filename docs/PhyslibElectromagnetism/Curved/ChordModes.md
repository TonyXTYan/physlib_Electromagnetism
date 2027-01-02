# The angular modes of a chordal pole

Module `PhyslibElectromagnetism.Curved.ChordModes`, source [`PhyslibElectromagnetism/Curved/ChordModes.lean`](../../../PhyslibElectromagnetism/Curved/ChordModes.lean).

Use s = √(2−2 cos θ) on a unit sphere. After the azimuthal integral,
the measure is s ds. The singularity 1/s is integrable and contributes
exactly one to each Legendre mode, including the monopole. The identities
below use the same Legendre polynomials as the Maxwell angular modes.

### `PhyslibElectromagnetism.Curved.Chord.z`

Cosine of the polar angle in chordal coordinates.

```lean
def PhyslibElectromagnetism.Curved.Chord.z (s : ℝ) : ℝ
```

Definition:

```lean
def z (s : ℝ) := 1-s^2/2
```

### `PhyslibElectromagnetism.Curved.Chord.P`

Legendre polynomial in chordal coordinates.

```lean
def PhyslibElectromagnetism.Curved.Chord.P (l : ℕ) (s : ℝ) : ℝ
```

Definition:

```lean
def P (l : ℕ) (s : ℝ) := legendre l (z s)
```

### `PhyslibElectromagnetism.Curved.Chord.mode`

A mode contribution at the pole. The function ρ includes the
Jacobian s and so may extend continuously even for a singular field.

```lean
def PhyslibElectromagnetism.Curved.Chord.mode (ρ : ℝ → ℝ) (l : ℕ) : ℝ
```

Definition:

```lean
def mode (ρ : ℝ → ℝ) (l : ℕ) :=
  (2*(l:ℝ)+1)/2 * ∫ s in (0 : ℝ)..2, P l s * ρ s
```

### `PhyslibElectromagnetism.Curved.Chord.continuous_P`

Continuous polynomial representative at every degree.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.continuous_P (l : ℕ) :
  Continuous (PhyslibElectromagnetism.Curved.Chord.P l)
```

### `PhyslibElectromagnetism.Curved.Chord.dP`

Chordal differentiation including both endpoints.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.dP (l : ℕ) (s : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Chord.P l)
    (-s * PhyslibElectromagnetism.Curved.Angular.D l 1 (PhyslibElectromagnetism.Curved.Chord.z s)) s
```

### `PhyslibElectromagnetism.Curved.Chord.ends`

Boundary terms for a neighbouring Legendre pair.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.ends (l : ℕ) :
  PhyslibElectromagnetism.Curved.Chord.P l 0 = 1 ∧
    PhyslibElectromagnetism.Curved.Chord.P l 2 + PhyslibElectromagnetism.Curved.Chord.P (l + 1) 2 =
      0
```

### `PhyslibElectromagnetism.Curved.Chord.singular`

Every individual regularisation counterterm is the same.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.singular (l : ℕ) :
  PhyslibElectromagnetism.Curved.Chord.mode (fun x => 1) l = 1
```

### `PhyslibElectromagnetism.Curved.Chord.dirichlet_deriv`

The partial angular sum is a single endpoint derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.dirichlet_deriv (l : ℕ) (s : ℝ) :
  HasDerivAt
    (fun t =>
      PhyslibElectromagnetism.Curved.Chord.P l t + PhyslibElectromagnetism.Curved.Chord.P (l + 1) t)
    (-s * ∑ k ∈ Finset.range (l + 1), (2 * ↑k + 1) * PhyslibElectromagnetism.Curved.Chord.P k s) s
```

### `PhyslibElectromagnetism.Curved.Chord.difference_deriv`

The difference of neighbouring modes controls the pair integral
away from zero chordal distance.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.difference_deriv (l : ℕ) (s : ℝ) :
  HasDerivAt
      (fun t =>
        PhyslibElectromagnetism.Curved.Chord.P (l + 1) t -
          PhyslibElectromagnetism.Curved.Chord.P l t)
      (-s *
        (PhyslibElectromagnetism.Curved.Angular.D (l + 1) 1
            (PhyslibElectromagnetism.Curved.Chord.z s) -
          PhyslibElectromagnetism.Curved.Angular.D l 1 (PhyslibElectromagnetism.Curved.Chord.z s)))
      s ∧
    (1 + PhyslibElectromagnetism.Curved.Chord.z s) *
        (PhyslibElectromagnetism.Curved.Angular.D (l + 1) 1
            (PhyslibElectromagnetism.Curved.Chord.z s) -
          PhyslibElectromagnetism.Curved.Angular.D l 1 (PhyslibElectromagnetism.Curved.Chord.z s)) =
      (↑l + 1) *
        (PhyslibElectromagnetism.Curved.Chord.P l s +
          PhyslibElectromagnetism.Curved.Chord.P (l + 1) s)
```

### `PhyslibElectromagnetism.Curved.Chord.bound`

Uniform bound in the closed angular interval for all degrees.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.bound (l : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 2) :
  ‖PhyslibElectromagnetism.Curved.Chord.P l s‖ ≤ 1
```

Hypotheses:

- `hs : s ∈ Set.Icc 0 2`
