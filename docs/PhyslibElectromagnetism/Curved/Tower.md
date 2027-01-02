# The alternating Kerr–Newman extension

Module `PhyslibElectromagnetism.Curved.Tower`, source [`PhyslibElectromagnetism/Curved/Tower.lean`](../../../PhyslibElectromagnetism/Curved/Tower.lean).

At every integer level use an outer bifurcation chart on r > r₋
and an inner bifurcation chart on r < r₊. The disjoint middle strips
are paired at the same and the next level respectively. We construct
the actual topological quotient, prove it Hausdorff and show that
there is a new bifurcation surface at every level. This construction
uses unwrapped azimuth and excludes the axes and the curvature ring.
The inner chart includes negative radii.

This is an explicit extension through all the simple horizons. The
Hausdorff and continuation results here do not assert that every
isometric embedding into a larger spacetime is surjective.

### `PhyslibElectromagnetism.Curved.Kruskal.Pair`

A pair of distinct positive horizon radii, larger first.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Pair (M a Q h k : ℝ) : Prop
```

Definition:

```lean
structure Pair (M a Q h k : ℝ) : Prop where
  outer : Simple M a Q h
  inner : Simple M a Q k
  ordered : k < h
  positive : 0 < k
```

### `PhyslibElectromagnetism.Curved.Kruskal.subextremal`

All positive-mass strictly subextremal black holes with nonzero
charge or spin yield a pair of positive simple roots.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.subextremal {M a Q : ℝ} (hm : 0 < M)
  (hs : a ^ 2 + Q ^ 2 < M ^ 2) (hp : 0 < a ^ 2 + Q ^ 2) :
  PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q (M + √(M ^ 2 - (a ^ 2 + Q ^ 2)))
    (M - √(M ^ 2 - (a ^ 2 + Q ^ 2)))
```

Hypotheses:

- `hm : 0 < M`
- `hs : a ^ 2 + Q ^ 2 < M ^ 2`
- `hp : 0 < a ^ 2 + Q ^ 2`

### `PhyslibElectromagnetism.Curved.Kruskal.rotating_pair`

The radii 4 and 2 used in the charged rotating horizon check.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.rotating_pair :
  PhyslibElectromagnetism.Curved.Kruskal.Pair 3 2 2 4 2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.join`

Adjacent blocks meet along precisely k < r < h, with opposite
signs of V giving different neighbours.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.join {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) :
  PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k (Set.Ioi k) (Set.Iio h)
```

Definition:

```lean
def join : Join M a Q h k (Ioi k) (Iio h) :=
  ⟨p.outer, p.inner, p.ordered, p.ordered, lt_irrefl h, lt_irrefl k, isOpen_Ioi, isOpen_Iio,
    p.positive.trans p.ordered, p.positive, 1⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Extension`

The countable union with its overlaps identified and quotient topology.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Pair.Extension {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Type
```

Definition:

```lean
abbrev Extension := Weld.Space p.join.transition
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.outer_open`

The entire family of outer charts embeds openly.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.outer_open {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Weld.left p.join.transition)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.inner_open`

The entire family of inner charts embeds openly.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.inner_open {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Weld.right p.join.transition)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.separated`

Opposite ends cannot be doubled by gluing. Points outside the
common strips on opposite sides are separated by the radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.separated {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : T2Space p.Extension
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.same_event`

Characterisation of cross-chart equality, with no implicit
identification of levels at either horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.same_event {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k)
  (x : PhyslibElectromagnetism.Curved.Kruskal.Region a h (Set.Ioi k))
  (y : PhyslibElectromagnetism.Curved.Kruskal.Region a k (Set.Iio h)) :
  PhyslibElectromagnetism.Curved.Weld.left p.join.transition x =
      PhyslibElectromagnetism.Curved.Weld.right p.join.transition y ↔
    PhyslibElectromagnetism.Curved.Kruskal.radius h (↑x).2 < h ∧
      ↑y =
        ((↑x).1 + if PhyslibElectromagnetism.Curved.Kruskal.side (↑x).2 = true then 0 else 1,
          PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k (↑x).2)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.vertex`

Chosen equatorial point on each outer bifurcation sphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.vertex {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) : p.Extension
```

Definition:

```lean
def vertex (n : ℤ) : p.Extension :=
  Weld.left p.join.transition ⟨(n,0), by simpa [radius, offset] using p.ordered,
    at_origin _ (p.positive.trans p.ordered), by simp⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.infinitely_many`

The extension has infinitely many distinct bifurcation points,
even at fixed radius, latitude and azimuth.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.infinitely_many {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Function.Injective p.vertex
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.outerEvent`

Embed an advanced event on a specified level of the outer family.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.outerEvent {a h k : ℝ} (M : ℝ) (n : ℤ) (b : Bool)
  (y : SpaceTime) (hy : PhyslibElectromagnetism.Curved.Ingoing.regular a y)
  (hz : y.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1) (hr : k < y.val 3 (Sum.inr 0)) :
  PhyslibElectromagnetism.Curved.Kruskal.Region a h (Set.Ioi k)
```

Definition:

```lean
def outerEvent (M : ℝ) (n : ℤ) (b : Bool) (y : SpaceTime 3)
    (hy : Ingoing.regular a y) (hz : y Z₂ ∈ Ioo (-1 : ℝ) 1) (hr : k < y U₁) :
    Region a h (Ioi k) :=
  ⟨(n, embed M a h b y), by simpa only [mem_Ioi, radius_embed] using hr,
    by simpa [valid, scale, embed, radius, offset, div_mul_cancel₀ _ (signed_ne _ _),
      Ingoing.regular, weight] using hy, by simpa [embed] using hz⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.innerEvent`

The same advanced coordinates embedded in an inner family.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.innerEvent {a h k : ℝ} (M : ℝ) (n : ℤ) (b : Bool)
  (y : SpaceTime) (hy : PhyslibElectromagnetism.Curved.Ingoing.regular a y)
  (hz : y.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1) (hr : y.val 3 (Sum.inr 0) < h) :
  PhyslibElectromagnetism.Curved.Kruskal.Region a k (Set.Iio h)
```

Definition:

```lean
def innerEvent (M : ℝ) (n : ℤ) (b : Bool) (y : SpaceTime 3)
    (hy : Ingoing.regular a y) (hz : y Z₂ ∈ Ioo (-1 : ℝ) 1) (hr : y U₁ < h) :
    Region a k (Iio h) :=
  ⟨(n, embed M a k b y), by simpa only [mem_Iio, radius_embed] using hr,
    by simpa [valid, scale, embed, radius, offset, div_mul_cancel₀ _ (signed_ne _ _),
      Ingoing.regular, weight] using hy, by simpa [embed] using hz⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.level_rule`

At fixed advanced coordinates in the strip, the sign of V exactly
determines whether the level stays the same or increases by one.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.level_rule {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n m : ℤ) (b : Bool) {y : SpaceTime}
  (hy : PhyslibElectromagnetism.Curved.Ingoing.regular a y)
  (hz : y.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1) (hl : k < y.val 3 (Sum.inr 0))
  (hu : y.val 3 (Sum.inr 0) < h) :
  PhyslibElectromagnetism.Curved.Weld.left p.join.transition
        (PhyslibElectromagnetism.Curved.Kruskal.Pair.outerEvent M n b y hy hz hl) =
      PhyslibElectromagnetism.Curved.Weld.right p.join.transition
        (PhyslibElectromagnetism.Curved.Kruskal.Pair.innerEvent M m b y hy hz hu) ↔
    m = n + if b = true then 0 else 1
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hy : PhyslibElectromagnetism.Curved.Ingoing.regular a y`
- `hz : y.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1`
- `hl : k < y.val 3 (Sum.inr 0)`
- `hu : y.val 3 (Sum.inr 0) < h`
