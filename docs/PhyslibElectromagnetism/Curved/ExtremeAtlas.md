# Spherical atlas for the double root

Module `PhyslibElectromagnetism.Curved.ExtremeAtlas`, source [`PhyslibElectromagnetism/Curved/ExtremeAtlas.lean`](../../../PhyslibElectromagnetism/Curved/ExtremeAtlas.lean).

The two embeddings are local charts after choosing coordinates on S².
On the open angular cylinder the physical gluing agrees with the
coordinate reflection used for the metric and electromagnetic field.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.chartSet`

The individual spherical chart omits just Σ = 0.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.chartSet (a : ℝ) :
  Set PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block
```

Definition:

```lean
def chartSet (a : ℝ) := {z : Block | sigma a z.1.2 (z.2.val 2) ≠ 0}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.chart_open`

The chart domain is open, including over the degenerate horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.chart_open (a : ℝ) :
  IsOpen (PhyslibElectromagnetism.Curved.Kruskal.Extremal.chartSet a)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.atLevel`

Use the copy labelled n.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.atLevel {a : ℝ} (n : ℤ)
  (x : ↑(PhyslibElectromagnetism.Curved.Kruskal.Extremal.chartSet a)) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.Pieces a
```

Definition:

```lean
def atLevel (n : ℤ) (x : chartSet a) : Pieces a := ⟨(n,x.val),x.property⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.level_embedding`

Each level is open in the family.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.level_embedding (a : ℝ) (n : ℤ) :
  Topology.IsOpenEmbedding (PhyslibElectromagnetism.Curved.Kruskal.Extremal.atLevel n)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.cover`

Every event belongs to a regular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.cover {M a : ℝ}
  (x : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a) :
  ∃ f, Topology.IsOpenEmbedding f ∧ x ∈ Set.range f
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.local_chart`

Stereographic coordinates on the sphere give four-dimensional charts.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.local_chart {M a : ℝ}
  (x : PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a) : ∃ e, x ∈ e.source
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.atlas`

A charted space on the extremal quotient with its original topology.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.atlas (M a : ℝ) :
  ChartedSpace PhyslibElectromagnetism.Curved.Kruskal.Model
    (PhyslibElectromagnetism.Curved.Kruskal.Extremal.Tower M a)
```

Definition:

```lean
@[instance_reducible] def atlas (M a : ℝ) : ChartedSpace Model (Tower M a) where
  atlas := Set.range fun x => (local_chart x).choose
  chartAt x := (local_chart x).choose
  mem_chart_source x := (local_chart x).choose_spec
  chart_mem_atlas x := ⟨x, rfl⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.project`

Standard angular projection and regular time coordinates.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.project (x : SpaceTime)
  (hx : x.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block
```

Definition:

```lean
def project (x : SpaceTime 3) (hx : x Z₂ ∈ Ioo (-1 : ℝ) 1) : Block :=
  ((x V₀,x U₁),direction hx (x P₃))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.angular`

The two forms of the gluing map agree before and after projection,
including the longitude reflection.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.angular {x : SpaceTime} (M a : ℝ)
  (hx : x.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap M a
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.project x hx) =
    PhyslibElectromagnetism.Curved.Kruskal.Extremal.project
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a x) hx
```

Hypotheses:

- `hx : x.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1`
