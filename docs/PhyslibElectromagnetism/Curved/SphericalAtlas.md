# Four-dimensional charts on the physical extension

Module `PhyslibElectromagnetism.Curved.SphericalAtlas`, source [`PhyslibElectromagnetism/Curved/SphericalAtlas.lean`](../../../PhyslibElectromagnetism/Curved/SphericalAtlas.lean).

At each integer level the shell is open in a product of two real
coordinates with the unit sphere. Compose the two open embeddings
with Mathlib's stereographic charts to obtain local coordinates
without exceptional angular directions.

### `PhyslibElectromagnetism.Curved.Kruskal.Model`

Four real coordinates with the stereographic plane as the last two.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Model : Type
```

Definition:

```lean
abbrev Model := (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.patch`

Open domain at a single level, including the angular sphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.patch (a h : ℝ) (I : Set ℝ) :
  Set PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block
```

Definition:

```lean
def patch (a h : ℝ) (I : Set ℝ) : Set Block :=
  {z | radius h (read z) ∈ I ∧ scale a h (read z) ≠ 0}
```

### `PhyslibElectromagnetism.Curved.Kruskal.continuous_scale`

Continuity of Σ on all radial coordinates, even at the ring.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.continuous_scale (a h : ℝ) :
  Continuous (PhyslibElectromagnetism.Curved.Kruskal.scale a h)
```

### `PhyslibElectromagnetism.Curved.Kruskal.patch_open`

Only a closed set has been removed from the product domain.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.patch_open {I : Set ℝ} (a h : ℝ) (ho : IsOpen I) :
  IsOpen (PhyslibElectromagnetism.Curved.Kruskal.patch a h I)
```

Hypotheses:

- `ho : IsOpen I`

### `PhyslibElectromagnetism.Curved.Kruskal.place`

A level in the union of the spherical charts.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.place {a h : ℝ} {I : Set ℝ} (n : ℤ)
  (x : ↑(PhyslibElectromagnetism.Curved.Kruskal.patch a h I)) :
  PhyslibElectromagnetism.Curved.Kruskal.Shell a h I
```

Definition:

```lean
def place (n : ℤ) (x : patch a h I) : Shell a h I := ⟨(n,x.val),x.property⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.place_open`

Each individual level embeds as an open subset.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.place_open {I : Set ℝ} (a h : ℝ) (ho : IsOpen I) (n : ℤ) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Kruskal.place n)
```

Hypotheses:

- `ho : IsOpen I`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.block_nhds`

Every point lies in the image of an open subset of ℝ² × S².

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.block_nhds {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) :
  ∃ U, IsOpen U ∧ ∃ f, Topology.IsOpenEmbedding f ∧ x ∈ Set.range f
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.stereographic`

Four-dimensional local coordinates even at a pole of the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.stereographic {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) : ∃ e, x ∈ e.source
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.atlas`

Mathlib charted space for the two spherical families glued in the middle.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.atlas {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) :
  ChartedSpace PhyslibElectromagnetism.Curved.Kruskal.Model p.Spacetime
```

Definition:

```lean
@[instance_reducible] def atlas : ChartedSpace Model p.Spacetime where
  atlas := Set.range fun x => (p.stereographic x).choose
  chartAt x := (p.stereographic x).choose
  mem_chart_source x := (p.stereographic x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩
```
