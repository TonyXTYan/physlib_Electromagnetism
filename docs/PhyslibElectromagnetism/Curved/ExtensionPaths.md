# Paths through the rotating extension

Module `PhyslibElectromagnetism.Curved.ExtensionPaths`, source [`PhyslibElectromagnetism/Curved/ExtensionPaths.lean`](../../../PhyslibElectromagnetism/Curved/ExtensionPaths.lean).

In each chart a straight contraction of U and V keeps the radius between
the initial radius and the horizon. We bend the path off the equator in
the interior if necessary, avoiding the ring even for negative initial
radius. The two signs of the exponential link successive copies.

### `PhyslibElectromagnetism.Curved.Kruskal.to_level`

Each integer level of a rotating chart is path connected through
its bifurcation surface, including the negative-radius sheet.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.to_level {a h : ℝ} {I : Set ℝ} (hh : 0 < h) (ha : a ≠ 0)
  (hi : h ∈ I) (hc : Convex ℝ I) (y : PhyslibElectromagnetism.Curved.Kruskal.Region a h I) :
  Joined ⟨((↑y).1, 0), ⋯⟩ y
```

Hypotheses:

- `hh : 0 < h`
- `ha : a ≠ 0`
- `hi : h ∈ I`
- `hc : Convex ℝ I`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.innerVertex`

The corresponding point at the inner bifurcation.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.innerVertex {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) : p.Extension
```

Definition:

```lean
def innerVertex (n : ℤ) : p.Extension :=
  Weld.right p.join.transition ⟨(n,0), by simpa [radius, offset] using p.ordered,
    at_origin _ p.positive, by simp⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.across`

A path through either component of the common strip.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.across {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (ha : a ≠ 0) (n : ℤ) (b : Bool) :
  Joined (p.vertex n) (p.innerVertex (n + if b = true then 0 else 1))
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.step`

Successive outer copies are joined through their shared inner copy.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.step {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (ha : a ≠ 0) (n : ℤ) :
  Joined (p.vertex n) (p.vertex (n + 1))
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.connected`

One path component contains all levels and both types of horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.connected {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (ha : a ≠ 0) :
  PathConnectedSpace p.Extension
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`
