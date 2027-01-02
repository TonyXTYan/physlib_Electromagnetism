# Transition between neighbouring Kerr–Newman regions

Module `PhyslibElectromagnetism.Curved.HorizonStrip`, source [`PhyslibElectromagnetism/Curved/HorizonStrip.lean`](../../../PhyslibElectromagnetism/Curved/HorizonStrip.lean).

Take a separate copy of each region at every integer level. The two
components of the intermediate strip are distinguished by the sign of
V. On one component the transition preserves the level, on the other it
changes it by one. All coordinate transitions factor through the advanced
chart, so earlier metric and gauge comparisons apply on every level.

### `PhyslibElectromagnetism.Curved.Kruskal.at_origin`

The point at a bifurcation sphere with zero latitude coordinate
and zero azimuth. This supplies an explicit point on every level.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.at_origin {h : ℝ} (a : ℝ) (hh : 0 < h) :
  PhyslibElectromagnetism.Curved.Kruskal.valid a h 0
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibElectromagnetism.Curved.Kruskal.changeRoot`

Change root at fixed advanced coordinates, preserving the sign of V.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.changeRoot (M a h k : ℝ) (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def changeRoot (M a h k : ℝ) (x : SpaceTime 3) :=
  embed M a k (side x) (advanced M a h x)
```

### `PhyslibElectromagnetism.Curved.Kruskal.radius_change`

Physical radius is independent of the choice of root.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.radius_change (M a h k : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.radius k
      (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k x) =
    PhyslibElectromagnetism.Curved.Kruskal.radius h x
```

### `PhyslibElectromagnetism.Curved.Kruskal.polar_change`

The angular cosine is unchanged on the strip.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.polar_change (M a h k : ℝ) (x : SpaceTime) :
  (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k x).val 3 (Sum.inr 1) =
    x.val 3 (Sum.inr 1)
```

### `PhyslibElectromagnetism.Curved.Kruskal.side_change`

Analytic overlaps use the same signed half in both charts.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.side_change (M a h k : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.side
      (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k x) =
    PhyslibElectromagnetism.Curved.Kruskal.side x
```

### `PhyslibElectromagnetism.Curved.Kruskal.common`

Both descriptions give the very same advanced event.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.common {M a Q k : ℝ}
  (K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k) (h : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.advanced M a k
      (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k x) =
    PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x
```

Hypotheses:

- `K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k`

### `PhyslibElectromagnetism.Curved.Kruskal.roundtrip`

The change of root is reversible off the V = 0 branch.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.roundtrip {M a Q h : ℝ} {x : SpaceTime} {k : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k) (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a k h
      (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k x) =
    x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k`
- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.analytic_change`

Fixed-sign components of the coordinate transition are analytic.
The sign is locally constant on the intermediate strip.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.analytic_change {x : SpaceTime} (M a h k : ℝ)
  (hv : x.val 3 (Sum.inl 0) ≠ 0) (j : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun z => (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k z).val 3 j) x
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Region`

A member of one countable family of open regions, parametrised by
its root and the allowed radius interval. The angular variable here
is on the azimuthal cover and −1 < u < 1.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Region (a h : ℝ) (I : Set ℝ) : Type
```

Definition:

```lean
abbrev Region (a h : ℝ) (I : Set ℝ) :=
  {p : ℤ × SpaceTime 3 // radius h p.2 ∈ I ∧ valid a h p.2 ∧ p.2 Z₂ ∈ Ioo (-1) 1}
```

### `PhyslibElectromagnetism.Curved.Kruskal.radius_continuous`

The radial function is continuous even on both branches.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.radius_continuous (h : ℝ) :
  Continuous (PhyslibElectromagnetism.Curved.Kruskal.radius h)
```

### `PhyslibElectromagnetism.Curved.Kruskal.region_open`

Each family consists of open subsets of the coordinate spaces.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.region_open {I : Set ℝ} (a h : ℝ) (ho : IsOpen I) :
  IsOpen
    {p |
      PhyslibElectromagnetism.Curved.Kruskal.radius h p.2 ∈ I ∧
        PhyslibElectromagnetism.Curved.Kruskal.valid a h p.2 ∧
          p.2.val 3 (Sum.inr 1) ∈ Set.Ioo (-1) 1}
```

Hypotheses:

- `ho : IsOpen I`

### `PhyslibElectromagnetism.Curved.Kruskal.Join`

A transition with the source and target roots omitted from each
other's domain. This is what separates neighbouring horizons.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Join (M a Q h k : ℝ) (I J : Set ℝ) : Type
```

Definition:

```lean
structure Join (M a Q h k : ℝ) (I J : Set ℝ) where
  first : Simple M a Q h
  second : Simple M a Q k
  ih : h ∈ I
  jk : k ∈ J
  jh : h ∉ J
  ik : k ∉ I
  hi : IsOpen I
  hj : IsOpen J
  hp : 0 < h
  kp : 0 < k
  step : ℤ
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.rev`

The backward transition reverses the level shift.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.rev {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) :
  PhyslibElectromagnetism.Curved.Kruskal.Join M a Q k h J I
```

Definition:

```lean
def rev : Join M a Q k h J I :=
  ⟨e.second, e.first, e.jk, e.ih, e.ik, e.jh, e.hj, e.hi, e.kp, e.hp, -e.step⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.strip`

The common strip in the first chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.strip {M a Q h k : ℝ} {I J : Set ℝ} :
  PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J →
    Set (PhyslibElectromagnetism.Curved.Kruskal.Region a h I)
```

Definition:

```lean
def strip (_ : Join M a Q h k I J) : Set (Region a h I) :=
  {p | radius h p.val.2 ∈ J}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.strip_open`

The radial overlap defines an open subset.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.strip_open {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) : IsOpen e.strip
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.nonzero`

Both U and V are nonzero between the roots.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.nonzero {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  (p : PhyslibElectromagnetism.Curved.Kruskal.Region a h I) (hp : p ∈ e.strip) :
  (↑p).2.val 3 (Sum.inr 0) ≠ 0 ∧ (↑p).2.val 3 (Sum.inl 0) ≠ 0
```

Hypotheses:

- `hp : p ∈ e.strip`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.forward`

Total representative of the map, with the default value outside
the strip never used by the partial homeomorphism.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.forward {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  (p : PhyslibElectromagnetism.Curved.Kruskal.Region a h I) :
  PhyslibElectromagnetism.Curved.Kruskal.Region a k J
```

Definition:

```lean
def forward (p : Region a h I) : Region a k J := by
  classical
  by_cases hp : p ∈ e.strip
  · exact ⟨(p.val.1 + if side p.val.2 then 0 else e.step, changeRoot M a h k p.val.2),
      by simpa only [radius_change] using (show radius h p.val.2 ∈ J from hp),
      by simpa only [valid, scale, radius_change, polar_change] using p.property.2.1,
      by simpa only [polar_change] using p.property.2.2⟩
  · exact ⟨(0,0), by simpa [radius, offset] using e.jk, at_origin _ e.kp, by simp⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.forward_val`

Coordinate expression including the level change.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.forward_val {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  (p : PhyslibElectromagnetism.Curved.Kruskal.Region a h I) (hp : p ∈ e.strip) :
  ↑(e.forward p) =
    ((↑p).1 + if PhyslibElectromagnetism.Curved.Kruskal.side (↑p).2 = true then 0 else e.step,
      PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k (↑p).2)
```

Hypotheses:

- `hp : p ∈ e.strip`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.maps`

The two intermediate strips identify exactly.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.maps {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Region a h I} (hp : p ∈ e.strip) :
  e.forward p ∈ e.rev.strip
```

Hypotheses:

- `hp : p ∈ e.strip`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.back`

Neither a coordinate nor a level is lost on a round trip.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.back {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Region a h I} (hp : p ∈ e.strip) :
  e.rev.forward (e.forward p) = p
```

Hypotheses:

- `hp : p ∈ e.strip`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.continuous_forward`

The transition is continuous on both open components.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.continuous_forward {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) : ContinuousOn e.forward e.strip
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.transition`

The two components of the intermediate region are glued by an
open partial homeomorphism, including their integer labelling.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.transition {M a Q h k : ℝ} {I J : Set ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) :
  OpenPartialHomeomorph (PhyslibElectromagnetism.Curved.Kruskal.Region a h I)
    (PhyslibElectromagnetism.Curved.Kruskal.Region a k J)
```

Definition:

```lean
def transition : OpenPartialHomeomorph (Region a h I) (Region a k J) where
  toFun := e.forward
  invFun := e.rev.forward
  source := e.strip
  target := e.rev.strip
  map_source' _ := e.maps
  map_target' _ := e.rev.maps
  left_inv' _ := e.back
  right_inv' p hp := by
    have h := e.rev.back hp
    rw [show e.rev.rev = e by simp [rev]] at h
    exact h
  open_source := e.strip_open
  open_target := e.rev.strip_open
  continuousOn_toFun := e.continuous_forward
  continuousOn_invFun := e.rev.continuous_forward
```
