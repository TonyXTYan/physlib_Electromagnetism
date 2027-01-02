# Algebraic kernel of the Palatini connection variation

Module `PhyslibElectromagnetism.Curved.Projective`, source [`PhyslibElectromagnetism/Curved/Projective.lean`](../../../PhyslibElectromagnetism/Curved/Projective.lean).

Take A = Γ − Γ(g) in Physlib's index order, Aᵏᵢⱼ with derivative index i.
The term bilinear in A and a perturbation L is obtained from the two
quadratic products in the Ricci tensor. We solve for its full kernel
in four dimensions. For unrestricted variations there is one free
covector, acting by Aᵏᵢⱼ = δᵏⱼ Vᵢ. For torsion-free connections it
suffices to use torsion-free variations to get A = 0.

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots`

One upper and two lower indices of a connection difference at one event.

```lean
abbrev PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots : Type
```

Definition:

```lean
abbrev Slots := Idx → Tensor
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree`

Symmetry of the last two indices in the coordinate basis.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree
  (A : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) : Prop
```

Definition:

```lean
def TorsionFree (A : Slots) : Prop := ∀ a b c, A a b c = A a c b
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.shift`

Projective shift of a connection in the derivative-first convention.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.shift (V : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots
```

Definition:

```lean
def shift (V : Form) : Slots := fun a b c => if a = c then V b else 0
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.cross`

Bilinear part of the inverse metric contraction of Ricci, obtained
by inserting A + sL in its quadratic terms and retaining the linear term.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.cross (B : PhyslibElectromagnetism.Curved.Tensor)
  (A L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) : ℝ
```

Definition:

```lean
def cross (B : Tensor) (A L : Slots) : ℝ :=
  ∑ i, ∑ j, B i j * ∑ k, ∑ a, (L k k a * A a j i + A k k a * L a j i -
    (L k j a * A a k i + A k j a * L a k i))
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_shift`

A projective shift pairs to zero with every perturbation, including
those with torsion. This cancellation needs no signature condition.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_shift
  (B : PhyslibElectromagnetism.Curved.Tensor) (V : PhyslibElectromagnetism.Curved.Form)
  (L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B
      (PhyslibElectromagnetism.Curved.Gravity.Palatini.shift V) L =
    0
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_add`

Additivity in the perturbation.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_add
  (B : PhyslibElectromagnetism.Curved.Tensor)
  (A L M : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B A (L + M) =
    PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B A L +
      PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B A M
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_smul`

Scalar multiplication in the perturbation.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_smul
  (B : PhyslibElectromagnetism.Curved.Tensor)
  (A L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) (s : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B A (s • L) =
    s * PhyslibElectromagnetism.Curved.Gravity.Palatini.cross B A L
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_zero_iff`

In four dimensions the full kernel consists exactly of the
projective shifts. The converse holds for arbitrary, possibly
torsionful, variations.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.cross_zero_iff
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (A : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) :
  (∀ (L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots),
      PhyslibElectromagnetism.Curved.Gravity.Palatini.cross (C.ginvComp x) A L = 0) ↔
    ∃ V, A = PhyslibElectromagnetism.Curved.Gravity.Palatini.shift V
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.symmetric_kernel`

If the connection is torsion free, even testing only the symmetric
directions determines it uniquely.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.symmetric_kernel
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  {A : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots}
  (ha : PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree A)
  (hz :
    ∀ (L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots),
      PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree L →
        PhyslibElectromagnetism.Curved.Gravity.Palatini.cross (C.ginvComp x) A L = 0) :
  A = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `ha : PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree A`
- `hz : ∀ (L : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots), PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree L → PhyslibElectromagnetism.Curved.Gravity.Palatini.cross (C.ginvComp x) A L = 0`
