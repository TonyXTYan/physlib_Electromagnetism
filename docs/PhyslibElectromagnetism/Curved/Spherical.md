# Spherical horizon coordinates

Module `PhyslibElectromagnetism.Curved.Spherical`, source [`PhyslibElectromagnetism/Curved/Spherical.lean`](../../../PhyslibElectromagnetism/Curved/Spherical.lean).

Pass from the real azimuth to the physical two-sphere. A change of
co-rotating azimuth acts by a rotation, defined even at the poles.
The radial coordinates and rotation angle are read directly from the
signed Kerr–Newman transition. The angle adds on overlaps before
passing to the periodic quotient.

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky`

Cartesian representation of the angular sphere, with u last.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky : Set (EuclideanSpace ℝ (Fin 3))
```

Definition:

```lean
abbrev Sky := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block`

Domain coordinates V, U and the entire sphere.

```lean
abbrev PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block : Type
```

Definition:

```lean
abbrev Block := (ℝ × ℝ) × Sky
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.unit`

The unit constraint on the three angular variables.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.unit
  (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  (↑w).ofLp 0 ^ 2 + (↑w).ofLp 1 ^ 2 + (↑w).ofLp 2 ^ 2 = 1
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin`

Rotation by the co-rotating azimuth offset.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin (t : ℝ)
  (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky
```

Definition:

```lean
def spin (t : ℝ) (w : Sky) : Sky :=
  ⟨!₂[w.val 0 * Real.cos t - w.val 1 * Real.sin t,
    w.val 0 * Real.sin t + w.val 1 * Real.cos t, w.val 2], by
    rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simp [Fin.sum_univ_succ]
    linear_combination (w.val 0 ^ 2 + w.val 1 ^ 2) * Real.sin_sq_add_cos_sq t + unit w⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin_cont`

No longitude is needed to define the continuous change of angle.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin_cont :
  Continuous fun z => PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin z.1 z.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin_cancel`

Inverse rotations cancel including at both fixed points.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin_cancel (t : ℝ)
  (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin (-t)
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin t w) =
    w
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.read`

Read off the two radial components and the cosine of latitude,
using zero as the origin for computing an azimuth increment.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) : SpaceTime
```

Definition:

```lean
def read (z : Block) : SpaceTime 3 := principal z.1.1 (z.2.val 2) 0 z.1.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.read_cont`

The ordinary coordinate projection is continuous.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.read_cont :
  Continuous PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.move`

Signed transition with a physical angular sphere.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Spherical.move (M a h k : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block
```

Definition:

```lean
def move (M a h k : ℝ) (z : Block) : Block :=
  let y := changeRoot M a h k (read z)
  ((y V₀, y U₁), spin (y P₃) z.2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.read_move`

The lifted transformation forgets just the new azimuth.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.read_move (M a h k : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
          (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z)).val
      3 i =
    if i = Sum.inr 2 then 0
    else
      (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k
            (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z)).val
        3 i
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.radius_move`

Radius is well defined at an overlap of the physical charts.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.radius_move (M a h k : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  PhyslibElectromagnetism.Curved.Kruskal.radius k
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
        (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z)) =
    PhyslibElectromagnetism.Curved.Kruskal.radius h
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.latitude_move`

The angular cosine is unchanged by the transition.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.latitude_move (M a h k : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
          (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z)).val
      3 (Sum.inr 1) =
    (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inr 1)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.side_move`

The sign determining the level is unchanged.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.side_move (M a h k : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  PhyslibElectromagnetism.Curved.Kruskal.side
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
        (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z)) =
    PhyslibElectromagnetism.Curved.Kruskal.side
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.reverse`

Reversing the change gives the opposite angle and restores V and U.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.reverse {M a Q h k : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block)
  (hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a k h
          (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read
            (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z))).val
      3 i =
    if i = Sum.inr 2 then
      -(PhyslibElectromagnetism.Curved.Kruskal.changeRoot M a h k
              (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z)).val
          3 (Sum.inr 2)
    else (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 i
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k`
- `hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.reversible`

Exact round trip on the full angular sphere.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.reversible {M a Q h k : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block)
  (hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a k h
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k z) =
    z
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `K : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q k`
- `hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.move_cont`

Continuity on the open union of both intermediate strips.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.move_cont (M a h k : ℝ)
  {z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block}
  (hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0) :
  ContinuousAt (PhyslibElectromagnetism.Curved.Kruskal.Spherical.move M a h k) z
```

Hypotheses:

- `hv : (PhyslibElectromagnetism.Curved.Kruskal.Spherical.read z).val 3 (Sum.inl 0) ≠ 0`
