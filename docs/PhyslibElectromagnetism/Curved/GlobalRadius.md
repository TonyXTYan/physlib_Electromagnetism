# Radial data on the entire spherical tower

Module `PhyslibElectromagnetism.Curved.GlobalRadius`, source [`PhyslibElectromagnetism/Curved/GlobalRadius.lean`](../../../PhyslibElectromagnetism/Curved/GlobalRadius.lean).

The quotient has a continuous radius and a positive Σ. Each family
is the full preimage of its defining interval. A continuous path with
limiting radius in one of the intervals therefore stays in one level
of that family on its final segment.

### `PhyslibElectromagnetism.Curved.Kruskal.scale_bounds`

Bounds on the area factor, including the poles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.scale_bounds {a h : ℝ} {I : Set ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) :
  PhyslibElectromagnetism.Curved.Kruskal.radius h (PhyslibElectromagnetism.Curved.Kruskal.base z) ^
        2 ≤
      PhyslibElectromagnetism.Curved.Kruskal.scale a h
        (PhyslibElectromagnetism.Curved.Kruskal.base z) ∧
    PhyslibElectromagnetism.Curved.Kruskal.scale a h
        (PhyslibElectromagnetism.Curved.Kruskal.base z) ≤
      PhyslibElectromagnetism.Curved.Kruskal.radius h
            (PhyslibElectromagnetism.Curved.Kruskal.base z) ^
          2 +
        a ^ 2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.radial`

Global radius, valid on both sheets and every level.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.radial {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : p.Spacetime → ℝ
```

Definition:

```lean
def radial : p.Spacetime → ℝ :=
  Quotient.lift (Sum.elim (fun y => radius h (base y)) (fun y => radius k (base y))) (by
    rintro (y | y) (z | z) he
    · change y = z at he
      rw [he]
    · change y ∈ p.join.belt ∧ p.join.shift y = z at he
      rw [← he.2]
      exact (p.join.radial he.1).symm
    · change z ∈ p.join.belt ∧ p.join.shift z = y at he
      rw [← he.2]
      exact p.join.radial he.1
    · change y = z at he
      rw [he])
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.radial_cont`

Continuity across all signed transitions.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.radial_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Continuous p.radial
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.area_bounds`

No chart restriction is needed for the angular inequalities.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.area_bounds {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) :
  p.radial x ^ 2 ≤ p.areaFactor x ∧ p.areaFactor x ≤ p.radial x ^ 2 + a ^ 2
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.clock`

Positive conversion factor from affine to Mino time.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.clock {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) : ℝ
```

Definition:

```lean
def clock (x : p.Spacetime) := (p.areaFactor x)⁻¹
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.clock_bounds`

Bounds independent of the choice of angular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.clock_bounds {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) :
  0 < p.clock x ∧ p.clock x * p.radial x ^ 2 ≤ 1 ∧ 1 ≤ p.clock x * (p.radial x ^ 2 + a ^ 2)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.clock_limit`

With nonzero charge a finite scalar limit gives a finite limit
of the conversion factor. This does not presume a bound on r.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.clock_limit {M a Q h k T : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) {γ : ℝ → p.Spacetime} {c : ℝ}
  (hq : Q ≠ 0) (hc : Filter.Tendsto (p.invariant ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds c)) :
  ∃ b, Filter.Tendsto (p.clock ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds b)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hq : Q ≠ 0`
- `hc : Filter.Tendsto (p.invariant ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds c)`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.outer_range`

All events above the inner horizon have outer representatives.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.outer_range {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime)
  (hx : k < p.radial x) : x ∈ Set.range (PhyslibElectromagnetism.Curved.Weld.left p.join.physical)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hx : k < p.radial x`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.inner_range`

All events below the outer horizon have inner representatives.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.inner_range {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime)
  (hx : p.radial x < h) : x ∈ Set.range (PhyslibElectromagnetism.Curved.Weld.right p.join.physical)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hx : p.radial x < h`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.sum_roots`

Sum of the roots.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.sum_roots {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : h + k = 2 * M
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.fixed_level`

The level number stabilises in any one family containing a full
final segment of a continuous path.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.fixed_level.{u_1} {a h T : ℝ} {I : Set ℝ} {E : Type u_1}
  [TopologicalSpace E] {f : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I → E}
  (he : Topology.IsOpenEmbedding f) {γ : ℝ → E}
  (hc : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), ContinuousAt γ t)
  (hr : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), γ t ∈ Set.range f) :
  ∃ z n,
    (∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), f (z t) = γ t) ∧
      ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), (↑(z t)).1 = n
```

Hypotheses:

- `he : Topology.IsOpenEmbedding f`
- `hc : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), ContinuousAt γ t`
- `hr : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), γ t ∈ Set.range f`
