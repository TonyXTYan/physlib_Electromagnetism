# Connectivity through the double horizons

Module `PhyslibElectromagnetism.Curved.ExtremePaths`, source [`PhyslibElectromagnetism/Curved/ExtremePaths.lean`](../../../PhyslibElectromagnetism/Curved/ExtremePaths.lean).

In each rotating piece one can reach the north pole at positive radius
while avoiding the ring. A path across either one of the two open
components joins neighbouring levels in the quotient.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.to_pole`

A path in a single chart, from that level's north pole to
any event of positive, zero or negative radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.to_pole {M a : ℝ} (hm : 0 < M) (ha : a ≠ 0)
  (x : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a) :
  Joined
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.horizon hm a
      ((↑x).1, 0, PhyslibElectromagnetism.Curved.Kruskal.pole))
    x
```

Hypotheses:

- `hm : 0 < M`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.centre`

Two distinguished events in each pair of levels.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.centre {M : ℝ} (hm : 0 < M) (a : ℝ) (b : Bool)
  (n : ℤ) : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a
```

Definition:

```lean
def centre (hm : 0 < M) (a : ℝ) (b : Bool) (n : ℤ) : Tower M a :=
  if b then Weld.left (transition M a) (horizon hm a (n,0,pole))
  else Weld.right (transition M a) (horizon hm a (n,0,pole))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.link`

The regular strips on the two sides meet different copies.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.link {M a : ℝ} (hm : 0 < M) (ha : a ≠ 0) (n : ℤ)
  (b : Bool) :
  Joined (PhyslibElectromagnetism.Curved.Kruskal.Extremal.centre hm a true n)
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.centre hm a false
      (n + if b = true then 1 else 0))
```

Hypotheses:

- `hm : 0 < M`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.path_connected`

A single path component includes all reversed and advanced
charts and the two sets of disjoint degenerate horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.path_connected {M a : ℝ} (hm : 0 < M) (ha : a ≠ 0) :
  PathConnectedSpace (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a)
```

Hypotheses:

- `hm : 0 < M`
- `ha : a ≠ 0`
