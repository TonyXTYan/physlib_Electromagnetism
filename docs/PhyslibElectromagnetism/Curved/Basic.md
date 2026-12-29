# Maxwell fields in a coordinate chart

Module `PhyslibElectromagnetism.Curved.Basic`, source [`PhyslibElectromagnetism/Curved/Basic.lean`](../../../PhyslibElectromagnetism/Curved/Basic.lean).

Physlib's spacetime derivative acts on the four coordinate functions. The
Lorentzian metric used for contractions is supplied separately. In particular
the flat metric implicit in raising a Physlib special-relativistic potential
would give the wrong contraction here. We follow GRKit and EMKit's
`js/maxwell.js` with signature (−,+,+,+), G = c = 1 and Gaussian charge.
The covector has time component −Φ, so Fᵢ₀ = Eᵢ in an inertial frame.

### `PhyslibElectromagnetism.Curved.Idx`

Time followed by the three spatial coordinates, as in Physlib's chart API.

```lean
abbrev PhyslibElectromagnetism.Curved.Idx : Type
```

Definition:

```lean
abbrev Idx := Fin 1 ⊕ Fin 3
```

### `PhyslibElectromagnetism.Curved.Form`

Four components in a coordinate basis. Index position is specified at each use.

```lean
abbrev PhyslibElectromagnetism.Curved.Form : Type
```

Definition:

```lean
abbrev Form := Idx → ℝ
```

### `PhyslibElectromagnetism.Curved.Tensor`

A two-index array in the same basis.

```lean
abbrev PhyslibElectromagnetism.Curved.Tensor : Type
```

Definition:

```lean
abbrev Tensor := Idx → Idx → ℝ
```

### `PhyslibElectromagnetism.Curved.curl`

Antisymmetrise the array of first derivatives, derivative index first.

```lean
def PhyslibElectromagnetism.Curved.curl (dA : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def curl (dA : Tensor) (i j : Idx) : ℝ := dA i j - dA j i
```

### `PhyslibElectromagnetism.Curved.field`

Exterior derivative of a covector potential in commuting coordinates.

```lean
def PhyslibElectromagnetism.Curved.field (A : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (x : SpaceTime) : PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def field (A : SpaceTime 3 → Form) (x : SpaceTime 3) : Tensor :=
  curl (fun i j => ∂_ i (fun y => A y j) x)
```

### `PhyslibElectromagnetism.Curved.raise`

Raise both indices using the contravariant metric components.

```lean
def PhyslibElectromagnetism.Curved.raise (gi F : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def raise (gi F : Tensor) (i j : Idx) : ℝ := ∑ a, ∑ b, gi i a * gi j b * F a b
```

### `PhyslibElectromagnetism.Curved.flux`

Contravariant field density for coordinate volume factor w = √(−det g).

```lean
def PhyslibElectromagnetism.Curved.flux (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def flux (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) : ℝ := w x * raise (gi x) (F x) i j
```

### `PhyslibElectromagnetism.Curved.divergence`

Divergence on the first index of a contravariant tensor density.

```lean
def PhyslibElectromagnetism.Curved.divergence (H : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (x : SpaceTime) (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def divergence (H : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) : ℝ :=
  ∑ i, ∂_ i (fun y => H y i j) x
```

### `PhyslibElectromagnetism.Curved.closed`

Homogeneous Maxwell equation dF = 0 in a chart.

```lean
def PhyslibElectromagnetism.Curved.closed (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (x : SpaceTime) : Prop
```

Definition:

```lean
def closed (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Prop :=
  ∀ i j k : Idx, ∂_ i (fun y => F y j k) x + ∂_ j (fun y => F y k i) x +
    ∂_ k (fun y => F y i j) x = 0
```

### `PhyslibElectromagnetism.Curved.invariant`

Scalar contraction Fᵢⱼ Fⁱʲ.

```lean
def PhyslibElectromagnetism.Curved.invariant (gi F : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def invariant (gi F : Tensor) : ℝ := ∑ i, ∑ j, F i j * raise gi F i j
```

### `PhyslibElectromagnetism.Curved.stress`

Covariant Maxwell stress–energy, with the Gaussian factor 1/(4π).

```lean
def PhyslibElectromagnetism.Curved.stress (g gi F : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def stress (g gi F : Tensor) (i j : Idx) : ℝ :=
  ((∑ a, ∑ b, F i a * gi a b * F j b) - g i j * invariant gi F / 4) / (4 * Real.pi)
```

### `PhyslibElectromagnetism.Curved.field_skew`

Antisymmetry of the field of any potential.

```lean
theorem PhyslibElectromagnetism.Curved.field_skew (A : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.field A x i j = -PhyslibElectromagnetism.Curved.field A x j i
```

### `PhyslibElectromagnetism.Curved.raise_skew`

Raising both indices preserves antisymmetry.

```lean
theorem PhyslibElectromagnetism.Curved.raise_skew (gi F : PhyslibElectromagnetism.Curved.Tensor)
  (h : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.raise gi F i j = -PhyslibElectromagnetism.Curved.raise gi F j i
```

Hypotheses:

- `h : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
