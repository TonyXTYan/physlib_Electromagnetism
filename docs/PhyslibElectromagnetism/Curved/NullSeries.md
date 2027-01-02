# Volterra series on null rectangles

Module `PhyslibElectromagnetism.Curved.NullSeries`, source [`PhyslibElectromagnetism/Curved/NullSeries.lean`](../../../PhyslibElectromagnetism/Curved/NullSeries.lean).

In tortoise distance x put u = Δt − Δx and v = Δt + Δx, relative
to a source at x = a. For a continuous bounded radial wave potential
V we solve Rᵤᵥ = −V(x) R/4 with R = 1 on each null edge. The ordered
u integrations give a factorial, sufficient for convergence on every
finite rectangle. Joint continuity includes the source parameter.
Oriented integrals extend R smoothly through the characteristic edges
to the extent permitted by V. Retardation is imposed separately.

### `PhyslibElectromagnetism.Curved.NullGreen.Point`

Source tortoise distance and the two null displacements.

```lean
abbrev PhyslibElectromagnetism.Curved.NullGreen.Point : Type
```

Definition:

```lean
abbrev Point := ℝ × ℝ × ℝ
```

### `PhyslibElectromagnetism.Curved.NullGreen.coefficient`

The sign and factor follow from ∂ₜ² − ∂ₓ² = 4 ∂ᵤ∂ᵥ.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.coefficient (V : ℝ → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def coefficient (V : ℝ → ℝ) (x : Point) := -V (x.1 + (x.2.2 - x.2.1)/2) / 4
```

### `PhyslibElectromagnetism.Curved.NullGreen.step`

A single oriented Volterra integral with the potential included.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.step (V : ℝ → ℝ)
  (F : PhyslibElectromagnetism.Curved.NullGreen.Point → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def step (V : ℝ → ℝ) (F : Point → ℝ) (x : Point) :=
  ∫ s in (0 : ℝ)..x.2.1, ∫ t in (0 : ℝ)..x.2.2,
    coefficient V (x.1,s,t) * F (x.1,s,t)
```

### `PhyslibElectromagnetism.Curved.NullGreen.term`

Ordered interaction terms. The zeroth term is free propagation.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.term (V : ℝ → ℝ) :
  ℕ → PhyslibElectromagnetism.Curved.NullGreen.Point → ℝ
```

Definition:

```lean
def term (V : ℝ → ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 1
  | n+1 => step V (term V n)
```

### `PhyslibElectromagnetism.Curved.NullGreen.riemann`

Riemann function for the reduced radial wave operator.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.riemann (V : ℝ → ℝ)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) : ℝ
```

Definition:

```lean
def riemann (V : ℝ → ℝ) (x : Point) := ∑' n, term V n x
```

### `PhyslibElectromagnetism.Curved.NullGreen.coefficient_continuous`

Continuity of the coefficient in both endpoints.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.coefficient_continuous {V : ℝ → ℝ} (hv : Continuous V) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.coefficient V)
```

Hypotheses:

- `hv : Continuous V`

### `PhyslibElectromagnetism.Curved.NullGreen.primitive_continuous`

Joint continuity of a primitive along the v coordinate.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.primitive_continuous
  {F : PhyslibElectromagnetism.Curved.NullGreen.Point → ℝ} (hf : Continuous F) :
  Continuous fun x => ∫ (t : ℝ) in 0..x.2.2, F (x.1, x.2.1, t)
```

Hypotheses:

- `hf : Continuous F`

### `PhyslibElectromagnetism.Curved.NullGreen.step_continuous`

The Volterra operator preserves joint continuity.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.step_continuous {V : ℝ → ℝ}
  {F : PhyslibElectromagnetism.Curved.NullGreen.Point → ℝ} (hv : Continuous V) (hf : Continuous F) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.step V F)
```

Hypotheses:

- `hv : Continuous V`
- `hf : Continuous F`

### `PhyslibElectromagnetism.Curved.NullGreen.term_continuous`

Every term is continuous even before selecting the causal quadrant.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.term_continuous {V : ℝ → ℝ} (hv : Continuous V) (n : ℕ) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.term V n)
```

Hypotheses:

- `hv : Continuous V`

### `PhyslibElectromagnetism.Curved.NullGreen.abs_segment`

Absolute values on either orientation of a characteristic segment.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.abs_segment {u s : ℝ} (hs : s ∈ Set.uIcc 0 u) : |s| ≤ |u|
```

Hypotheses:

- `hs : s ∈ Set.uIcc 0 u`

### `PhyslibElectromagnetism.Curved.NullGreen.Bounded`

A physical upper bound on |V|/4 controls the whole kernel.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Bounded (V : ℝ → ℝ) (C : ℝ) : Prop
```

Definition:

```lean
def Bounded (V : ℝ → ℝ) (C : ℝ) := 0 ≤ C ∧ ∀ x, ‖V x‖ ≤ 4*C
```

### `PhyslibElectromagnetism.Curved.NullGreen.coefficient_bound`

The coefficient inherits the factor of one fourth.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.coefficient_bound {V : ℝ → ℝ} {C : ℝ}
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) :
  ‖PhyslibElectromagnetism.Curved.NullGreen.coefficient V x‖ ≤ C
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.estimate`

Factorial majorant valid for arbitrarily large displacements.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.estimate {V : ℝ → ℝ} {C : ℝ}
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (n : ℕ) (a u v : ℝ) :
  ‖PhyslibElectromagnetism.Curved.NullGreen.term V n (a, u, v)‖ ≤
    (C * |v|) ^ n / ↑n.factorial * |u| ^ n
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.uniform_estimate`

Majorant uniform on the entire rectangle and in source location.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.uniform_estimate {V : ℝ → ℝ} {C u v : ℝ}
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (n : ℕ)
  {x : PhyslibElectromagnetism.Curved.NullGreen.Point} (hu : |x.2.1| ≤ u) (hv : |x.2.2| ≤ v) :
  ‖PhyslibElectromagnetism.Curved.NullGreen.term V n x‖ ≤ (C * v * u) ^ n / ↑n.factorial
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hu : |x.2.1| ≤ u`
- `hv : |x.2.2| ≤ v`

### `PhyslibElectromagnetism.Curved.NullGreen.summable`

The series converges absolutely at all finite displacements.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.summable {V : ℝ → ℝ} {C : ℝ}
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C)
  (x : PhyslibElectromagnetism.Curved.NullGreen.Point) :
  Summable fun n => PhyslibElectromagnetism.Curved.NullGreen.term V n x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.riemann_continuous`

Joint continuity in source location and the two characteristic offsets.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.riemann_continuous {V : ℝ → ℝ} {C : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) :
  Continuous (PhyslibElectromagnetism.Curved.NullGreen.riemann V)
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
