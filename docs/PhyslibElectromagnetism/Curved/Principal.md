# Global continuation of the ingoing principal congruence

Module `PhyslibElectromagnetism.Curved.Principal`, source [`PhyslibElectromagnetism/Curved/Principal.lean`](../../../PhyslibElectromagnetism/Curved/Principal.lean).

Map the advanced solution with arbitrary real radius into the spherical
tower. Its two descriptions agree on an open overlap. For rotating
solutions the off-equatorial principal rays continue to all real values
of their affine parameter. For nonzero charge the equatorial rays have
no finite-curvature continuation through r = 0.

### `PhyslibElectromagnetism.Curved.Kruskal.Event`

Regular advanced events with unwrapped azimuth and no axis points.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Event (a : ℝ) : Type
```

Definition:

```lean
abbrev Event (a : ℝ) :=
  {y : SpaceTime 3 // Ingoing.regular a y ∧ y Z₂ ∈ Ioo (-1 : ℝ) 1}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.lift`

Global insertion of an advanced chart in a signed pair of levels.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.lift {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool)
  (y : PhyslibElectromagnetism.Curved.Kruskal.Event a) : p.Extension
```

Definition:

```lean
def lift (y : Event a) : p.Extension :=
  if hl : k < y.val U₁ then
    Weld.left p.join.transition (outerEvent (M := M) n b y.val y.property.1 y.property.2 hl)
  else
    Weld.right p.join.transition (innerEvent (M := M) (n + if b then 0 else 1) b y.val
      y.property.1 y.property.2 ((le_of_not_gt hl).trans_lt p.ordered))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_outer`

Outer representation above the inner horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_outer {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool)
  {y : PhyslibElectromagnetism.Curved.Kruskal.Event a} (hl : k < (↑y).val 3 (Sum.inr 0)) :
  p.lift n b y =
    PhyslibElectromagnetism.Curved.Weld.left p.join.transition
      (PhyslibElectromagnetism.Curved.Kruskal.Pair.outerEvent M n b ↑y ⋯ ⋯ hl)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hl : k < (↑y).val 3 (Sum.inr 0)`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_inner`

Inner representation below the outer horizon, with the level
shift determined by the chosen sign.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_inner {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool)
  {y : PhyslibElectromagnetism.Curved.Kruskal.Event a} (hu : (↑y).val 3 (Sum.inr 0) < h) :
  p.lift n b y =
    PhyslibElectromagnetism.Curved.Weld.right p.join.transition
      (PhyslibElectromagnetism.Curved.Kruskal.Pair.innerEvent M (n + if b = true then 0 else 1) b ↑y
        ⋯ ⋯ hu)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hu : (↑y).val 3 (Sum.inr 0) < h`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_cont`

The advanced chart maps continuously through both roots.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.lift_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool) :
  Continuous (p.lift n b)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.insert`

The corresponding events on the physical angular sphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.insert {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool)
  (y : PhyslibElectromagnetism.Curved.Kruskal.Event a) : p.Spacetime
```

Definition:

```lean
def insert (y : Event a) : p.Spacetime := p.project (p.lift n b y)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.insert_cont`

Continuity includes the two horizon crossings on each level.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.insert_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool) :
  Continuous (p.insert n b)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.ricci_insert`

The curvature scalar on this image is the Ricci contraction of
the advanced Einstein–Maxwell solution.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.ricci_insert {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool)
  (y : PhyslibElectromagnetism.Curved.Kruskal.Event a) :
  p.invariant (p.insert n b y) =
    PhyslibElectromagnetism.Curved.Kruskal.ricciSquare
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) ↑y
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.through`

A principal null ray at nonzero spin and non-equatorial latitude
has an image through both horizons for every real affine parameter.
Nullity and the geodesic equation use the actual advanced connection.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.through {M a Q h k u : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool) (ha : a ≠ 0)
  (hu : u ∈ Set.Ioo (-1) 1) (he : u ≠ 0) (v φ : ℝ) :
  ∃ γ,
    Continuous γ ∧
      ∀ (r : ℝ),
        p.invariant (γ r) = 4 * Q ^ 4 / (r ^ 2 + a ^ 2 * u ^ 2) ^ 4 ∧
          (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).gComp
                (PhyslibElectromagnetism.Curved.Kruskal.principal v u φ r) (Sum.inr 0) (Sum.inr 0) =
              0 ∧
            (∀ (i : Fin 1 ⊕ Fin 3),
                (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel
                    (PhyslibElectromagnetism.Curved.Kruskal.principal v u φ r) i (Sum.inr 0)
                    (Sum.inr 0) =
                  0) ∧
              (∀ (i : Fin 1 ⊕ Fin 3),
                  HasDerivAt
                    (fun s => (PhyslibElectromagnetism.Curved.Kruskal.principal v u φ s).val 3 i)
                    (if i = Sum.inr 0 then 1 else 0) r) ∧
                ∃ y,
                  ↑y = PhyslibElectromagnetism.Curved.Kruskal.principal v u φ r ∧
                    γ r = p.insert n b y
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `ha : a ≠ 0`
- `hu : u ∈ Set.Ioo (-1) 1`
- `he : u ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.obstruction`

For nonzero charge no equatorial principal ray ending at the ring
can be assigned an endpoint with continuous finite Ricci invariant,
even in a further extension of the tower.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.obstruction.{u_1} {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) (n : ℤ) (b : Bool) {E : Type u_1}
  [TopologicalSpace E] (hq : Q ≠ 0) (v φ : ℝ) (γ : ℝ → p.Spacetime)
  (hr :
    ∀ r > 0,
      ∃ y, ↑y = PhyslibElectromagnetism.Curved.Kruskal.principal v 0 φ r ∧ γ r = p.insert n b y)
  (f : p.Spacetime → E) (R : E → ℝ) (hc : ∀ (z : p.Spacetime), R (f z) = p.invariant z) {z : E}
  (hz : ContinuousAt R z) : ¬Filter.Tendsto (fun r => f (γ r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds z)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `hq : Q ≠ 0`
- `hr : ∀ r > 0, ∃ y, ↑y = PhyslibElectromagnetism.Curved.Kruskal.principal v 0 φ r ∧ γ r = p.insert n b y`
- `hc : ∀ (z : p.Spacetime), R (f z) = p.invariant z`
- `hz : ContinuousAt R z`
