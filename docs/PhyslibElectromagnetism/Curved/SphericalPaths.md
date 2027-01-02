# Connectivity with the axes included

Module `PhyslibElectromagnetism.Curved.SphericalPaths`, source [`PhyslibElectromagnetism/Curved/SphericalPaths.lean`](../../../PhyslibElectromagnetism/Curved/SphericalPaths.lean).

Where r is nonzero we may change angular direction freely. At r = 0
we first move the radial coordinates to the bifurcation sphere,
keeping the direction fixed away from the equator. This also gives a
path from each negative sheet to all positive sheets.

### `PhyslibElectromagnetism.Curved.Kruskal.pole`

North pole of the horizon sphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.pole : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky
```

Definition:

```lean
def pole : Sky := ⟨!₂[0,0,1], by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.shell_joined`

The regular part at fixed level is path connected through the
bifurcation sphere when the spin is nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.shell_joined {a h : ℝ} {I : Set ℝ} (hr : 0 < h) (hi : h ∈ I)
  (hc : Convex ℝ I) (ha : a ≠ 0) (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) :
  Joined
    (PhyslibElectromagnetism.Curved.Kruskal.bifurcate a hr hi (↑z).1
      PhyslibElectromagnetism.Curved.Kruskal.pole)
    z
```

Hypotheses:

- `hr : 0 < h`
- `hi : h ∈ I`
- `hc : Convex ℝ I`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.innerPole`

Inner bifurcation point on the axis.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.innerPole {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) : p.Spacetime
```

Definition:

```lean
def innerPole (n : ℤ) : p.Spacetime :=
  Weld.right p.join.physical (bifurcate a p.positive p.ordered n pole)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.link`

The signs on the common strip connect the two neighbouring levels.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.link {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (ha : a ≠ 0) (n : ℤ) (b : Bool) :
  Joined (p.spheres (n, PhyslibElectromagnetism.Curved.Kruskal.pole))
    (p.innerPole (n + if b = true then 0 else 1))
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.path_connected`

A single path component through both horizons, all angles and all
integer levels, including the negative-radius regions.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.path_connected {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (ha : a ≠ 0) :
  PathConnectedSpace p.Spacetime
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`
