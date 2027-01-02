# A maximality criterion for Kerr–Newman

Module `PhyslibElectromagnetism.Curved.Maximality`, source [`PhyslibElectromagnetism/Curved/Maximality.lean`](../../../PhyslibElectromagnetism/Curved/Maximality.lean).

Any proper open image in a connected Hausdorff space admitting a
locally connecting family of arcs has a first exit along such an arc.
The geometric hypotheses below only concern the portions of those
arcs inside the stationary solution. They do not prescribe behaviour
at the boundary of the image.

The application is conditional. To apply it to every C² isometric
extension one would still have to supply locally connecting timelike
segments and verify that their interior lifts satisfy the Hamiltonian
chart hypotheses, including for exceptional axis or horizon segments.

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs`

Joining nearby points is allowed to take two legs. This permits
a future-directed segment and a past-directed segment rather than
requiring nearby points to be chronologically related.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs.{u_2} (Y : Type u_2) [TopologicalSpace Y] :
  Type u_2
```

Definition:

```lean
structure Arcs (Y : Type*) [TopologicalSpace Y] where
  family : Set (ℝ → Y)
  continuous : ∀ c ∈ family, ContinuousOn c (Icc 0 1)
  local_join : ∀ y : Y, ∀ᶠ x in 𝓝 y, ∃ c ∈ family, ∃ d ∈ family,
    c 0 = x ∧ c 1 = d 0 ∧ d 1 = y
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.traverse`

For an open set, continuation from the left at every potential
first exit is enough to traverse the entire arc.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.traverse.{u_1} {Y : Type u_1} [TopologicalSpace Y]
  {O : Set Y} (ho : IsOpen O) {c : ℝ → Y} (hc : ContinuousOn c (Set.Icc 0 1)) (hx : c 0 ∈ O)
  (ext : ∀ t ∈ Set.Ioc 0 1, (∀ s ∈ Set.Ico 0 t, c s ∈ O) → c t ∈ O) : c 1 ∈ O
```

Hypotheses:

- `ho : IsOpen O`
- `hc : ContinuousOn c (Set.Icc 0 1)`
- `hx : c 0 ∈ O`
- `ext : ∀ t ∈ Set.Ioc 0 1, (∀ s ∈ Set.Ico 0 t, c s ∈ O) → c t ∈ O`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs.exhaust`

Open domains closed under first-exit continuation are the whole
connected target.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs.exhaust.{u_1} {Y : Type u_1}
  [TopologicalSpace Y] [PreconnectedSpace Y]
  (A : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs Y) {O : Set Y} (ho : IsOpen O)
  (hne : O.Nonempty)
  (ext : ∀ c ∈ A.family, ∀ t ∈ Set.Ioc 0 1, (∀ s ∈ Set.Ico 0 t, c s ∈ O) → c t ∈ O) : O = Set.univ
```

Hypotheses:

- `[PreconnectedSpace Y]`
- `ho : IsOpen O`
- `hne : O.Nonempty`
- `ext : ∀ c ∈ A.family, ∀ t ∈ Set.Ioc 0 1, (∀ s ∈ Set.Ico 0 t, c s ∈ O) → c t ∈ O`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Compatible`

Compatibility is tested solely on half-open initial segments
lying in the given open image. The Hamilton data can depend on this
segment and the parameter may be any affine normalisation.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Canonical.Compatible.{u_1} {M a Q h : ℝ} {Y : Type u_1}
  [TopologicalSpace Y] {k : ℝ} (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k)
  (A : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs Y) (F : p.Spacetime → Y) : Prop
```

Definition:

```lean
def Compatible (p : Pair M a Q h k) (A : Arcs Y) (F : p.Spacetime → Y) :=
  ∀ c ∈ A.family, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ γ : ℝ → p.Spacetime,
    (∀ s ∈ Ico 0 t, F (γ s) = c s) →
    ∃ d w K, 0 < d.μ ∧ Trajectory p d t γ w K
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.maximal`

No proper connected Hausdorff extension with continuous Ricci
square and a locally connecting family of compatible timelike arcs.
The charge of the spacetime is nonzero. For geodesics take d.q = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.maximal.{u_1} {M a Q h : ℝ} {Y : Type u_1}
  [TopologicalSpace Y] {k : ℝ} {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k}
  [T2Space Y] [PreconnectedSpace Y] (hq : Q ≠ 0) {F : p.Spacetime → Y}
  (hf : Topology.IsOpenEmbedding F) {S : Y → ℝ} (hs : Continuous S)
  (he : ∀ (z : p.Spacetime), S (F z) = p.invariant z)
  (A : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Arcs Y)
  (ha : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Compatible p A F) : Function.Surjective F
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `[T2Space Y]`
- `[PreconnectedSpace Y]`
- `hq : Q ≠ 0`
- `hf : Topology.IsOpenEmbedding F`
- `hs : Continuous S`
- `he : ∀ (z : p.Spacetime), S (F z) = p.invariant z`
- `ha : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Compatible p A F`
