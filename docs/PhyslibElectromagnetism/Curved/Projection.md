# Passing from the azimuth cover to the angular sphere

Module `PhyslibElectromagnetism.Curved.Projection`, source [`PhyslibElectromagnetism/Curved/Projection.lean`](../../../PhyslibElectromagnetism/Curved/Projection.lean).

Send each lifted longitude to a direction on the unit sphere. The
coordinate map respects the signed horizon gluing including the
level shift, so the projection descends to the entire glued space.

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction`

The signed polar coordinate and an azimuth determine a point on S².

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1)
  (φ : ℝ) : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky
```

Definition:

```lean
def direction (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) : Sky :=
  ⟨!₂[Real.sqrt (1-u^2)*Real.cos φ, Real.sqrt (1-u^2)*Real.sin φ, u], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simp [Fin.sum_univ_succ, mul_pow, Real.sq_sqrt (show 0 ≤ 1-u^2 by
      nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)])]
    linear_combination (1-u^2) * Real.sin_sq_add_cos_sq φ⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.periodic`

The physical direction is periodic with period 2π.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.periodic {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1)
  (φ : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction hu (φ + 2 * Real.pi) =
    PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction hu φ
```

Hypotheses:

- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.add_angle`

Changing the reference meridian acts by the rotation on S².

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.add_angle {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1)
  (φ t : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction hu (φ + t) =
    PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin t
      (PhyslibElectromagnetism.Curved.Kruskal.Spherical.direction hu φ)
```

Hypotheses:

- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap`

Periodic projection of one regular chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap {a h : ℝ} {I : Set ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Region a h I) :
  PhyslibElectromagnetism.Curved.Kruskal.Shell a h I
```

Definition:

```lean
def wrap (z : Region a h I) : Shell a h I :=
  ⟨(z.val.1, (z.val.2 V₀,z.val.2 U₁), direction z.property.2.2 (z.val.2 P₃)),
    z.property.1, z.property.2.1.1⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap_cont`

Periodic projection is continuous on each family.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap_cont (a h : ℝ) (I : Set ℝ) :
  Continuous PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap
```

### `PhyslibElectromagnetism.Curved.Kruskal.Spherical.intertwine`

Compatibility with changing roots before or after projection.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Spherical.intertwine {M a Q h : ℝ} {I : Set ℝ} {k : ℝ}
  {J : Set ℝ} (e : PhyslibElectromagnetism.Curved.Kruskal.Join M a Q h k I J)
  {z : PhyslibElectromagnetism.Curved.Kruskal.Region a h I} (hz : z ∈ e.strip) :
  e.shift (PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap z) =
    PhyslibElectromagnetism.Curved.Kruskal.Spherical.wrap (e.forward z)
```

Hypotheses:

- `hz : z ∈ e.strip`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.project`

The unwrapped longitude projects onto physical directions in
either spherical chart, with the same result in the common region.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Pair.project {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : p.Extension → p.Spacetime
```

Definition:

```lean
def project : p.Extension → p.Spacetime :=
  Quotient.lift (Sum.elim (Weld.left p.join.physical ∘ wrap)
    (Weld.right p.join.physical ∘ wrap)) (by
      rintro (y | y) (z | z) he
      · change y = z at he
        rw [he]
      · change y ∈ p.join.strip ∧ p.join.forward y = z at he
        rw [← he.2]
        exact (Weld.overlap _ _ _).mpr ⟨he.1, intertwine p.join he.1⟩
      · change z ∈ p.join.strip ∧ p.join.forward z = y at he
        rw [← he.2]
        exact ((Weld.overlap p.join.physical (wrap z) (wrap (p.join.forward z))).mpr ⟨he.1, intertwine p.join he.1⟩).symm
      · change y = z at he
        rw [he])
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.project_cont`

Projection respects the topology of both quotients.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.project_cont {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k) : Continuous p.project
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
