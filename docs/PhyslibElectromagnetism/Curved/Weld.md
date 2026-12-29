# Gluing along an open strip

Module `PhyslibElectromagnetism.Curved.Weld`, source [`PhyslibElectromagnetism/Curved/Weld.lean`](../../../PhyslibElectromagnetism/Curved/Weld.lean).

For the alternating Kerr–Newman regions the atlas has two families of
charts, each a disjoint union. A single open partial homeomorphism
identifies their common strips. We need an explicit equality test in
the quotient and a separation criterion at the ends of each strip.
The latter prevents a doubled horizon in the resulting space.

### `PhyslibElectromagnetism.Curved.Weld.matchOn`

Overlap relation, with no identifications inside either family.

```lean
def PhyslibElectromagnetism.Curved.Weld.matchOn.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) : X ⊕ Y → X ⊕ Y → Prop
```

Definition:

```lean
def matchOn : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => x ∈ f.source ∧ f x = y
  | .inr y, .inl x => x ∈ f.source ∧ f x = y
```

### `PhyslibElectromagnetism.Curved.Weld.seam`

The overlap graph and its reverse are already transitively closed.

```lean
def PhyslibElectromagnetism.Curved.Weld.seam.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) : Setoid (X ⊕ Y)
```

Definition:

```lean
def seam : Setoid (X ⊕ Y) where
  r := matchOn f
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (x|y) <;> rfl
    · rintro (x|y) (z|w) h <;> simp only [matchOn] at * <;> first | exact h | exact h.symm
    · rintro (x|y) (s|t) (z|w) h k <;> simp only [matchOn] at *
      · exact h.trans k
      · exact h.symm ▸ k
      · exact f.injOn h.1 k.1 (h.2.trans k.2.symm)
      · exact ⟨h.1, h.2.trans k⟩
      · exact k ▸ h
      · exact h.2.symm.trans k.2
      · exact ⟨k.1, k.2.trans h.symm⟩
      · exact h.trans k
```

### `PhyslibElectromagnetism.Curved.Weld.Space`

Quotient with its final topology.

```lean
abbrev PhyslibElectromagnetism.Curved.Weld.Space.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) : Type (max u_2 u_1)
```

Definition:

```lean
abbrev Space := Quotient (seam f)
```

### `PhyslibElectromagnetism.Curved.Weld.left`

Inclusion of the first family of charts.

```lean
def PhyslibElectromagnetism.Curved.Weld.left.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) (x : X) :
  PhyslibElectromagnetism.Curved.Weld.Space f
```

Definition:

```lean
def left (x : X) : Space f := Quotient.mk (seam f) (.inl x)
```

### `PhyslibElectromagnetism.Curved.Weld.right`

Inclusion of the second family of charts.

```lean
def PhyslibElectromagnetism.Curved.Weld.right.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) (y : Y) :
  PhyslibElectromagnetism.Curved.Weld.Space f
```

Definition:

```lean
def right (y : Y) : Space f := Quotient.mk (seam f) (.inr y)
```

### `PhyslibElectromagnetism.Curved.Weld.left_injective`

Distinct points of the first family remain distinct after gluing.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.left_injective.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) :
  Function.Injective (PhyslibElectromagnetism.Curved.Weld.left f)
```

### `PhyslibElectromagnetism.Curved.Weld.right_injective`

Distinct points of the second family remain distinct after gluing.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.right_injective.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) :
  Function.Injective (PhyslibElectromagnetism.Curved.Weld.right f)
```

### `PhyslibElectromagnetism.Curved.Weld.overlap`

Equality between the families is precisely transition on the strip.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.overlap.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
  PhyslibElectromagnetism.Curved.Weld.left f x = PhyslibElectromagnetism.Curved.Weld.right f y ↔
    x ∈ f.source ∧ ↑f x = y
```

### `PhyslibElectromagnetism.Curved.Weld.overlap_symm`

The reverse overlap can be tested in the second chart alone.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.overlap_symm.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
  PhyslibElectromagnetism.Curved.Weld.right f y = PhyslibElectromagnetism.Curved.Weld.left f x ↔
    y ∈ f.target ∧ ↑f.symm y = x
```

### `PhyslibElectromagnetism.Curved.Weld.cover`

The two inclusions cover the entire quotient.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.cover.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y)
  (z : PhyslibElectromagnetism.Curved.Weld.Space f) :
  z ∈ Set.range (PhyslibElectromagnetism.Curved.Weld.left f) ∨
    z ∈ Set.range (PhyslibElectromagnetism.Curved.Weld.right f)
```

### `PhyslibElectromagnetism.Curved.Weld.open_iff`

Openness can be checked in the two families of charts.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.open_iff.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y)
  (s : Set (PhyslibElectromagnetism.Curved.Weld.Space f)) :
  IsOpen s ↔
    IsOpen (PhyslibElectromagnetism.Curved.Weld.left f ⁻¹' s) ∧
      IsOpen (PhyslibElectromagnetism.Curved.Weld.right f ⁻¹' s)
```

### `PhyslibElectromagnetism.Curved.Weld.left_open`

The first family embeds as an open subspace.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.left_open.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Weld.left f)
```

### `PhyslibElectromagnetism.Curved.Weld.right_open`

The second family embeds as an open subspace.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.right_open.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Weld.right f)
```

### `PhyslibElectromagnetism.Curved.Weld.hausdorff`

If the remaining ends of the families are separated by a common
continuous radius, the gluing has no doubled limit points.

```lean
theorem PhyslibElectromagnetism.Curved.Weld.hausdorff.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [TopologicalSpace X] [TopologicalSpace Y] (f : OpenPartialHomeomorph X Y) [T2Space X] [T2Space Y]
  {r : X → ℝ} {s : Y → ℝ} (hr : Continuous r) (hs : Continuous s)
  (he : ∀ x ∈ f.source, s (↑f x) = r x) (gap : ∀ x ∉ f.source, ∀ y ∉ f.target, s y < r x) :
  T2Space (PhyslibElectromagnetism.Curved.Weld.Space f)
```

Hypotheses:

- `[T2Space X]`
- `[T2Space Y]`
- `hr : Continuous r`
- `hs : Continuous s`
- `he : ∀ x ∈ f.source, s (↑f x) = r x`
- `gap : ∀ x ∉ f.source, ∀ y ∉ f.target, s y < r x`
