# Kerr–Newman tower with physical angular spheres

Module `PhyslibElectromagnetism.Curved.SphericalTower`, source [`PhyslibElectromagnetism/Curved/SphericalTower.lean`](../../../PhyslibElectromagnetism/Curved/SphericalTower.lean).

Both spherical families contain full copies of the horizon branches
including their axes. The intermediate regions are glued using the
rotations of Spherical and the same integer rule as the open cover.

### `PhyslibElectromagnetism.Curved.Kruskal.Shell`

Regular spherical blocks excluding just the ring and radii outside the interval.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Shell (a h : ℝ) (I : Set ℝ) : Type
```

Definition:

```lean
abbrev Shell (a h : ℝ) (I : Set ℝ) :=
  {x : ℤ × Block // radius h (read x.2) ∈ I ∧ scale a h (read x.2) ≠ 0}
```

### `PhyslibElectromagnetism.Curved.Kruskal.base`

Read the radial coordinates from a spherical family.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.base {a h : ℝ} {I : Set ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) : SpaceTime
```

Definition:

```lean
def base (p : Shell a h I) := read p.val.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.base_cont`

The base projection is continuous even at the poles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.base_cont (a h : ℝ) (I : Set ℝ) :
  Continuous PhyslibElectromagnetism.Curved.Kruskal.base
```

### `PhyslibElectromagnetism.Curved.Kruskal.bifurcate`

Each angular direction gives a bifurcation point.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.bifurcate {h : ℝ} {I : Set ℝ} (a : ℝ) (hr : 0 < h)
  (hi : h ∈ I) (n : ℤ) (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  PhyslibElectromagnetism.Curved.Kruskal.Shell a h I
```

Definition:

```lean
def bifurcate (a : ℝ) (hr : 0 < h) (hi : h ∈ I) (n : ℤ) (w : Sky) : Shell a h I :=
  ⟨(n, (0,0), w), by simpa [radius, offset, Spherical.read, principal] using hi, by
    simp [scale, sigma, radius, offset, Spherical.read, principal]
    positivity⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.belt`

The domain of the spherical overlap.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.belt {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ} :
  PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J →
    Set (PhyslibElectromagnetism.Curved.Kruskal.Shell a h I)
```

Definition:

```lean
def belt (_ : Join M a Q h k I J) : Set (Shell a h I) :=
  {p | radius h (base p) ∈ J}
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.belt_open`

The overlap is open, without an angle restriction.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.belt_open {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) : IsOpen e.belt
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.away`

The logarithm is regular on the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.away {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hp : p ∈ e.belt) :
  (PhyslibElectromagnetism.Curved.Kruskal.base p).val 3 (Sum.inl 0) ≠ 0
```

Hypotheses:

- `hp : p ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.shift`

Spherical change of root. Outside the common domain use the
target's bifurcation sphere as the unused default.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.shift {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  (p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) :
  PhyslibElectromagnetism.Curved.Kruskal.Shell a k J
```

Definition:

```lean
def shift (p : Shell a h I) : Shell a k J := by
  classical
  by_cases hp : p ∈ e.belt
  · exact ⟨(p.val.1 + if side (base p) then 0 else e.step, move M a h k p.val.2),
      by simpa only [radius_move] using (show radius h (read p.val.2) ∈ J from hp),
      by simpa only [scale, radius_move, latitude_move] using p.property.2⟩
  · exact bifurcate a e.kp e.jk 0 p.val.2.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.shift_eq`

Exact level and spherical coordinates of the image.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.shift_eq {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hp : p ∈ e.belt) :
  ↑(e.shift p) =
    ((↑p).1 +
        if
            PhyslibElectromagnetism.Curved.Kruskal.side
                (PhyslibElectromagnetism.Curved.Kruskal.base p) =
              true then
          0
        else e.step,
      PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k (↑p).2)
```

Hypotheses:

- `hp : p ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.radial`

Both descriptions of a physical event use the same radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.radial {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hp : p ∈ e.belt) :
  PhyslibElectromagnetism.Curved.Kruskal.radius k
      (PhyslibElectromagnetism.Curved.Kruskal.base (e.shift p)) =
    PhyslibElectromagnetism.Curved.Kruskal.radius h (PhyslibElectromagnetism.Curved.Kruskal.base p)
```

Hypotheses:

- `hp : p ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.inside`

Image of the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.inside {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hp : p ∈ e.belt) :
  e.shift p ∈ e.rev.belt
```

Hypotheses:

- `hp : p ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.inverse`

Reversing both the rotation and level shift.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.inverse {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {p : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} (hp : p ∈ e.belt) :
  e.rev.shift (e.shift p) = p
```

Hypotheses:

- `hp : p ∈ e.belt`

### `PhyslibElectromagnetism.Curved.Kruskal.Join.shift_cont`

Continuity of the gluing, with the level shift locally constant.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Join.shift_cont {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) : ContinuousOn e.shift e.belt
```

### `PhyslibElectromagnetism.Curved.Kruskal.Join.physical`

The physical gluing map for the charged rotating spacetime.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Join.physical {M a Q h : ℝ} {I J : Set ℝ} {k : ℝ}
  (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J) :
  OpenPartialHomeomorph (PhyslibElectromagnetism.Curved.Kruskal.Shell a h I)
    (PhyslibElectromagnetism.Curved.Kruskal.Shell a k J)
```

Definition:

```lean
def physical : OpenPartialHomeomorph (Shell a h I) (Shell a k J) where
  toFun := e.shift
  invFun := e.rev.shift
  source := e.belt
  target := e.rev.belt
  map_source' _ := e.inside
  map_target' _ := e.rev.inside
  left_inv' _ := e.inverse
  right_inv' p hp := by
    have hi := e.rev.inverse hp
    rw [show e.rev.rev = e by simp [rev]] at hi
    exact hi
  open_source := e.belt_open
  open_target := e.rev.belt_open
  continuousOn_toFun := e.shift_cont
  continuousOn_invFun := e.rev.shift_cont
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Spacetime`

Spherical Kerr–Newman extension through the alternating simple roots.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Pair.Spacetime {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Type
```

Definition:

```lean
abbrev Spacetime := Weld.Space p.join.physical
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.hausdorff`

The spherical extension is Hausdorff.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.hausdorff {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : T2Space p.Spacetime
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.countable`

There is a countable basis for the topology of the whole extension.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.countable {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : SecondCountableTopology p.Spacetime
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.spheres`

An entire sphere at every outer bifurcation.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.spheres {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k)
  (z : ℤ × ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) : p.Spacetime
```

Definition:

```lean
def spheres (z : ℤ × Sky) : p.Spacetime :=
  Weld.left p.join.physical (bifurcate a (p.positive.trans p.ordered) p.ordered z.1 z.2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.distinct`

Neither the separate copies nor any of the angular directions
within one sphere are identified at the bifurcation.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.distinct {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Function.Injective p.spheres
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
