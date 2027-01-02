# The alternating extension of extremal Kerr–Newman

Module `PhyslibElectromagnetism.Curved.ExtremeTower`, source [`PhyslibElectromagnetism/Curved/ExtremeTower.lean`](../../../PhyslibElectromagnetism/Curved/ExtremeTower.lean).

The extremal horizon has no bifurcation sphere in these charts. Glue
an integer family of advanced charts to a second family of reversed
retarded charts over the two open components r ≠ M. A common continuous
separator keeps the two sets of horizon points distinct, even though
their radii coincide.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces`

An entire family of regular advanced or reversed retarded blocks.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces (a : ℝ) : Type
```

Definition:

```lean
abbrev Pieces (a : ℝ) :=
  {z : ℤ × Block // sigma a z.2.1.2 (z.2.2.val 2) ≠ 0}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.away`

The two overlap components.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.away (M a : ℝ) :
  Set (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a)
```

Definition:

```lean
def away (M a : ℝ) : Set (Pieces a) := {x | x.val.2.1.2 ≠ M}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.continuous_r`

Radius is continuous on both families.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.continuous_r (a : ℝ) :
  Continuous fun x => (↑x).2.1.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.open_away`

Entire open gluing domain.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.open_away (M a : ℝ) :
  IsOpen (PhyslibElectromagnetism.Curved.Kruskal.Extremal.away M a)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.change`

Move up one level on the r < M side, staying at the same
level on the r > M side. The inverse has step −1.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.change {a : ℝ} (M : ℝ) (step : ℤ)
  (x : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a
```

Definition:

```lean
def change (M : ℝ) (step : ℤ) (x : Pieces a) : Pieces a :=
  ⟨(x.val.1 + if x.val.2.1.2 < M then step else 0, swap M a x.val.2), x.property⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.back`

Undo the level shift and the change of coordinates.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.back {a : ℝ} (M : ℝ) (step : ℤ)
  (x : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.change M (-step)
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.change M step x) =
    x
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.change_cont`

The level changes by a locally constant integer off the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.change_cont (M a : ℝ) (step : ℤ) :
  ContinuousOn (PhyslibElectromagnetism.Curved.Kruskal.Extremal.change M step)
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.away M a)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition`

The two open overlaps are identified by inverse homeomorphisms.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition (M a : ℝ) :
  OpenPartialHomeomorph (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a)
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a)
```

Definition:

```lean
def transition (M a : ℝ) : OpenPartialHomeomorph (Pieces a) (Pieces a) where
  toFun := change M 1
  invFun := change M (-1)
  source := away M a
  target := away M a
  map_source' _ hx := hx
  map_target' _ hx := hx
  left_inv' x _ := back M 1 x
  right_inv' x _ := by simpa using back M (-1) x
  open_source := open_away M a
  open_target := open_away M a
  continuousOn_toFun := change_cont M a 1
  continuousOn_invFun := change_cont M a (-1)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower`

Spherical tower for the double root. Interpreted as an electrovac
extension when M² = a² + Q².

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower (M a : ℝ) : Type
```

Definition:

```lean
abbrev Tower (M a : ℝ) := Weld.Space (transition M a)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.hausdorff`

No doubled horizon points. The rescaled time has opposite
limiting values on the two families at a degenerate horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.hausdorff {M : ℝ} (hm : 0 < M) (a : ℝ) :
  T2Space (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a)
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.countable`

Countable base despite the infinite repetition of horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.countable (M a : ℝ) :
  SecondCountableTopology (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.same_event`

The complete set of identifications, including the level.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.same_event {a : ℝ} (M : ℝ)
  (x y : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a) :
  PhyslibElectromagnetism.Curved.Weld.left
        (PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition M a) x =
      PhyslibElectromagnetism.Curved.Weld.right
        (PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition M a) y ↔
    (↑x).2.1.2 ≠ M ∧ PhyslibElectromagnetism.Curved.Kruskal.Extremal.change M 1 x = y
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon`

Every advanced horizon contains ℝ × S² and there is one on
each level. No quotient by translations along the generators.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon {M : ℝ} (hm : 0 < M) (a : ℝ)
  (z : ℤ × ℝ × ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a
```

Definition:

```lean
def horizon (hm : 0 < M) (a : ℝ) (z : ℤ × ℝ × Sky) : Pieces a :=
  ⟨(z.1,(z.2.1,M),z.2.2), by change M^2+a^2*(z.2.2.val 2)^2 ≠ 0; positivity⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizons`

The generators and the levels remain distinct in the extension.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizons {M : ℝ} (hm : 0 < M) (a : ℝ) :
  Function.Injective
    (PhyslibElectromagnetism.Curved.Weld.left
        (PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition M a) ∘
      PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon hm a)
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.disjoint`

Opposite horizon branches are disjoint at extremality.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.disjoint {M : ℝ} (hm : 0 < M) (a : ℝ)
  (z w : ℤ × ℝ × ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  PhyslibElectromagnetism.Curved.Weld.left
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition M a)
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon hm a z) ≠
    PhyslibElectromagnetism.Curved.Weld.right
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.transition M a)
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon hm a w)
```

Hypotheses:

- `hm : 0 < M`
