# Topology of the horizon extension

Module `PhyslibElectromagnetism.Curved.ExtensionAtlas`, source [`PhyslibElectromagnetism/Curved/ExtensionAtlas.lean`](../../../PhyslibElectromagnetism/Curved/ExtensionAtlas.lean).

The two families of coordinate domains are open and second countable.
Localising the open embeddings at a chosen integer gives charts with
model space Physlib's four-dimensional spacetime. The two transition
functions are computed in HorizonStrip. No points on the excluded
axes are used in this atlas.

### `PhyslibElectromagnetism.Curved.Kruskal.level_open`

Inclusion of an individual sheet in an integer family.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.level_open.{u_1} {E : Type u_1} [TopologicalSpace E]
  (n : ℤ) : Topology.IsOpenEmbedding fun x => (n, x)
```

### `PhyslibElectromagnetism.Curved.Kruskal.domain`

Model neighbourhood in one fixed copy.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.domain (a h : ℝ) (I : Set ℝ) : Set SpaceTime
```

Definition:

```lean
def domain (a h : ℝ) (I : Set ℝ) :=
  {x : SpaceTime 3 | radius h x ∈ I ∧ valid a h x ∧ x Z₂ ∈ Ioo (-1) 1}
```

### `PhyslibElectromagnetism.Curved.Kruskal.domain_open`

A copy of the signed coordinate chart has open domain.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.domain_open {I : Set ℝ} (a h : ℝ) (ho : IsOpen I) :
  IsOpen (PhyslibElectromagnetism.Curved.Kruskal.domain a h I)
```

Hypotheses:

- `ho : IsOpen I`

### `PhyslibElectromagnetism.Curved.Kruskal.level`

Inclusion into the disjoint union at fixed level.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.level {a h : ℝ} {I : Set ℝ} (n : ℤ)
  (x : ↑(PhyslibElectromagnetism.Curved.Kruskal.domain a h I)) :
  PhyslibElectromagnetism.Curved.Kruskal.Region a h I
```

Definition:

```lean
def level (n : ℤ) (x : domain a h I) : Region a h I := ⟨(n, x.val), x.property⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.level_embedding`

The discrete level does not add a dimension to the local charts.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.level_embedding {I : Set ℝ} (a h : ℝ) (ho : IsOpen I)
  (n : ℤ) : Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Kruskal.level n)
```

Hypotheses:

- `ho : IsOpen I`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.countable_basis`

Countably many regions still give a second countable space.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.countable_basis {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : SecondCountableTopology p.Extension
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.neighbourhood`

Every quotient point is in a four-dimensional open chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.neighbourhood {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Extension) :
  ∃ U, IsOpen U ∧ ∃ f, Topology.IsOpenEmbedding f ∧ x ∈ Set.range f
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.local_chart`

Local coordinates on the quotient near an arbitrary point.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.local_chart {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Extension) : ∃ e, x ∈ e.source
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.charts`

A Mathlib charted space on the glued quotient, modelled on four
real coordinates. Its underlying topology is the quotient topology.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.charts {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : ChartedSpace SpaceTime p.Extension
```

Definition:

```lean
@[instance_reducible] def charts : ChartedSpace (SpaceTime 3) p.Extension where
  atlas := Set.range fun x => (p.local_chart x).choose
  chartAt x := (p.local_chart x).choose
  mem_chart_source x := (p.local_chart x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩
```
