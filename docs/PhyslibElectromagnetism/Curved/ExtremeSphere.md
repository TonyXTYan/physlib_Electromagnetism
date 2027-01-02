# Angular transition for the extremal extension

Module `PhyslibElectromagnetism.Curved.ExtremeSphere`, source [`PhyslibElectromagnetism/Curved/ExtremeSphere.lean`](../../../PhyslibElectromagnetism/Curved/ExtremeSphere.lean).

Use a reflection of the unit sphere followed by a radius-dependent
rotation. It is an involution for every direction, including the axes.
This puts no quotient topology on a multi-valued angle.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror`

Reverse longitude while fixing the polar cosine.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror
  (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) :
  ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky
```

Definition:

```lean
def mirror (w : Sky) : Sky :=
  ⟨!₂[w.val 0,-w.val 1,w.val 2], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simpa [Fin.sum_univ_succ,add_assoc] using Spherical.unit w⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror_cont`

Continuous at both axes.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror_cont :
  Continuous PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.undo`

Two applications of the angular change cancel.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.undo
  (w : ↑PhyslibElectromagnetism.Curved.Kruskal.Spherical.Sky) (t : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin t
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror
        (PhyslibElectromagnetism.Curved.Kruskal.Spherical.spin t
          (PhyslibElectromagnetism.Curved.Kruskal.Extremal.mirror w))) =
    w
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap`

Spherical change from advanced to reversed retarded coordinates.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap (M a : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block
```

Definition:

```lean
def swap (M a : ℝ) (z : Block) : Block :=
  ((2*starTime M a z.1.2-z.1.1,z.1.2), spin (2*starAngle M a z.1.2) (mirror z.2))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap_twice`

Exact involution at all radii where the change is used.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap_twice (M a : ℝ)
  (z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block) :
  PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap M a
      (PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap M a z) =
    z
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap_cont`

The transition is continuous on each side of the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap_cont {M : ℝ} (a : ℝ)
  {z : PhyslibElectromagnetism.Curved.Kruskal.Spherical.Block} (hn : z.1.2 ≠ M) :
  ContinuousAt (PhyslibElectromagnetism.Curved.Kruskal.Extremal.swap M a) z
```

Hypotheses:

- `hn : z.1.2 ≠ M`
