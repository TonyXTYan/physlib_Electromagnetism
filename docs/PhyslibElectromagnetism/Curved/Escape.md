# Continuation and escape in the charged spherical tower

Module `PhyslibElectromagnetism.Curved.Escape`, source [`PhyslibElectromagnetism/Curved/Escape.lean`](../../../PhyslibElectromagnetism/Curved/Escape.lean).

The scalar 4Q⁴/Σ⁴ computed on the advanced chart extends to the entire
tower. On finitely many levels a simultaneous bound on V, U and this
scalar cuts out a compact set if we use the outer chart above the middle
radius and the inner chart below it. In particular a new endpoint in
any Hausdorff extension carrying a continuous scalar agreeing with
Ricci square must escape every such coordinate bound. No uniform
bound along all incomplete geodesics is assumed or concluded here.

### `PhyslibElectromagnetism.Curved.Kruskal.Join.same_scale`

The two angular representations give the same Σ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.same_scale {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {y : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hy : y ∈ e.belt) :
  PhyslibElectromagnetism.Curved.Kruskal.scale a h (PhyslibElectromagnetism.Curved.Kruskal.base y) =
    PhyslibElectromagnetism.Curved.Kruskal.scale a k
      (PhyslibElectromagnetism.Curved.Kruskal.base (e.shift y))
```

Hypotheses:

- `hy : y ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.areaFactor`

Σ as a single function on the quotient.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.areaFactor {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : p.Spacetime → ℝ
```

Definition:

```lean
def areaFactor : p.Spacetime → ℝ :=
  Quotient.lift (Sum.elim (fun y => scale a h (base y)) (fun y => scale a k (base y))) (by
    rintro (y | y) (z | z) he
    · change y = z at he
      rw [he]
    · change y ∈ p.join.belt ∧ p.join.shift y = z at he
      rw [← he.2]
      exact p.join.same_scale he.1
    · change z ∈ p.join.belt ∧ p.join.shift z = y at he
      rw [← he.2]
      exact (p.join.same_scale he.1).symm
    · change y = z at he
      rw [he])
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.area_ne`

The removed locus is exactly where Σ would vanish.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.area_ne {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) : p.areaFactor x ≠ 0
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.area_cont`

The area factor is continuous across every seam.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.area_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Continuous p.areaFactor
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.invariant`

Continuous continuation of the Ricci square from the advanced metric.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.invariant {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) : ℝ
```

Definition:

```lean
def invariant (x : p.Spacetime) := 4*Q^4 / p.areaFactor x ^ 4
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.invariant_cont`

The scalar stays continuous at the bifurcations and at the axes.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.invariant_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Continuous p.invariant
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.agreement`

Agreement with the tensor contraction wherever the advanced
metric is evaluated at matching radius and polar cosine.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.agreement {M a Q h : ℝ} {x : SpaceTime} {k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (z : p.Spacetime)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hs : p.areaFactor z = PhyslibElectromagnetism.Curved.Rotating.weight a x) :
  p.invariant z =
    PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) x
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hs : p.areaFactor z = PhyslibElectromagnetism.Curved.Rotating.weight a x`

### `PhyslibElectromagnetism.Curved.Kruskal.box`

Bounds on level and on the two radial coordinates. Angles vary freely.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.box (N : ℤ) (B : ℝ) :
  Set (ℤ × PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block)
```

Definition:

```lean
def box (N : ℤ) (B : ℝ) : Set (ℤ × Block) :=
  Icc (-N) N ×ˢ ((Icc (-B) B ×ˢ Icc (-B) B) ×ˢ univ)
```

### `PhyslibElectromagnetism.Curved.Kruskal.slab`

Finite truncation in a closed radial range, with curvature bounded above.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.slab (a h Q : ℝ) (J : Set ℝ) (N : ℤ) (B C : ℝ) :
  Set (ℤ × PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block)
```

Definition:

```lean
def slab (a h Q : ℝ) (J : Set ℝ) (N : ℤ) (B C : ℝ) : Set (ℤ × Block) :=
  box N B ∩ {z | radius h (read z.2) ∈ J ∧ 4*Q^4 ≤ C*scale a h (read z.2)^4}
```

### `PhyslibElectromagnetism.Curved.Kruskal.compact_slab`

Closed curvature cutoffs give compact sets without removing any poles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.compact_slab {J : Set ℝ} (a h Q : ℝ) (hc : IsClosed J)
  (N : ℤ) (B C : ℝ) : IsCompact (PhyslibElectromagnetism.Curved.Kruskal.slab a h Q J N B C)
```

Hypotheses:

- `hc : IsClosed J`

### `PhyslibElectromagnetism.Curved.Kruskal.compact_lift`

Nonzero charge lets us lift the whole compact slab to the regular
region. The inequality excludes the singular ring even in the closure.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.compact_lift {Q : ℝ} {I J : Set ℝ} (a h : ℝ) (hq : Q ≠ 0)
  (hc : IsClosed J) (hi : J ⊆ I) (N : ℤ) (B C : ℝ) :
  IsCompact ((fun z => ↑z) ⁻¹' PhyslibElectromagnetism.Curved.Kruskal.slab a h Q J N B C)
```

Hypotheses:

- `hq : Q ≠ 0`
- `hc : IsClosed J`
- `hi : J ⊆ I`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.window`

Use the chart of the nearer root, allowing both at the midpoint.
This avoids spurious coordinate growth near the other root.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.window {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (N : ℤ) (B : ℝ) : Set p.Spacetime
```

Definition:

```lean
def window (N : ℤ) (B : ℝ) : Set p.Spacetime :=
  (Weld.left p.join.physical '' {z | z.val ∈ box N B ∧ (h+k)/2 ≤ radius h (base z)}) ∪
  (Weld.right p.join.physical '' {z | z.val ∈ box N B ∧ radius k (base z) ≤ (h+k)/2})
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.exhaustion`

Every event belongs to some finite window.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.exhaustion {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (x : p.Spacetime) :
  ∃ N B, x ∈ p.window N B
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.compact_window`

Curvature-bounded windows are compact, on both sides of either horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.compact_window {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (hq : Q ≠ 0) (N : ℤ) (B C : ℝ) :
  IsCompact (p.window N B ∩ {x | p.invariant x ≤ C})
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hq : Q ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.escape`

A genuine new endpoint with finite curvature must eventually leave
each window. The curve may cross the seams arbitrarily many times.
Applies to any continuous inclusion into a Hausdorff space.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.escape.{u_1, u_2} {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) {E : Type u_1} {ι : Type u_2}
  [TopologicalSpace E] [T2Space E] {l : Filter ι} (hq : Q ≠ 0) {f : p.Spacetime → E}
  (hf : Continuous f) {y : E} (hy : y ∉ Set.range f) {c : ι → p.Spacetime}
  (he : Filter.Tendsto (fun i => f (c i)) l (nhds y)) {v : ℝ}
  (hv : Filter.Tendsto (fun i => p.invariant (c i)) l (nhds v)) (N : ℤ) (B : ℝ) :
  ∀ᶠ (i : ι) in l, c i ∉ p.window N B
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `[T2Space E]`
- `hq : Q ≠ 0`
- `hf : Continuous f`
- `hy : y ∉ Set.range f`
- `he : Filter.Tendsto (fun i => f (c i)) l (nhds y)`
- `hv : Filter.Tendsto (fun i => p.invariant (c i)) l (nhds v)`
