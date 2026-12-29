# Hemisphere transitions for the bifurcation chart

Module `PhyslibElectromagnetism.Curved.AxisTransition`, source [`PhyslibElectromagnetism/Curved/AxisTransition.lean`](../../../PhyslibElectromagnetism/Curved/AxisTransition.lean).

On either punctured hemisphere use the orthogonal projection
X = √(1 − u²) cos φ, Y = √(1 − u²) sin φ. The ray where a principal
argument jumps is allowed. A principal argument is used only to
exhibit a preimage, never as a global smooth inverse.

### `PhyslibElectromagnetism.Curved.Kruskal.offAxis`

Overlap of (V,U,u,φ) with a hemisphere disk.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.offAxis (x : SpaceTime) : Prop
```

Definition:

```lean
def offAxis (x : SpaceTime 3) : Prop := 0 < 1 - x X₂ ^ 2 ∧ x X₂ ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.diskMap`

Projection onto either disk, preserving both Kruskal coordinates.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskMap (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def diskMap (x : SpaceTime 3) : SpaceTime 3 :=
  let r := Real.sqrt (1 - x X₂ ^ 2)
  ⟨Sum.elim (fun _ => x V₀) ![x U₁, r * Real.cos (x Y₃), r * Real.sin (x Y₃)]⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.disk_projection`

The squared radius on the projected disk equals sin² θ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_projection {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) :
  PhyslibElectromagnetism.Curved.Kruskal.diskSq (PhyslibElectromagnetism.Curved.Kruskal.diskMap x) =
    1 - x.val 3 (Sum.inr 1) ^ 2
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.height_projection`

Squared height is independent of the choice of hemisphere sign.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.height_projection {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) :
  PhyslibElectromagnetism.Curved.Kruskal.heightSq
      (PhyslibElectromagnetism.Curved.Kruskal.diskMap x) =
    x.val 3 (Sum.inr 1) ^ 2
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.scale_projection`

The disk and angular expressions give the same Σ.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.scale_projection {x : SpaceTime} (a h : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x) :
  PhyslibElectromagnetism.Curved.Kruskal.axisScale a h
      (PhyslibElectromagnetism.Curved.Kruskal.diskMap x) =
    PhyslibElectromagnetism.Curved.Kruskal.scale a h x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.valid_projection`

The nonsingularity conditions transform on the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.valid_projection {a h : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  PhyslibElectromagnetism.Curved.Kruskal.diskValid a h
    (PhyslibElectromagnetism.Curved.Kruskal.diskMap x)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
- `hs : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.disk_covered`

Every noncentral point on either open disk comes from the
original angular chart, with either prescribed hemisphere sign.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_covered {x : SpaceTime}
  (hy : 0 < PhyslibElectromagnetism.Curved.Kruskal.diskSq x)
  (hz : 0 < PhyslibElectromagnetism.Curved.Kruskal.heightSq x) (s : ℝ) (hs : s ^ 2 = 1) :
  ∃ y,
    PhyslibElectromagnetism.Curved.Kruskal.offAxis y ∧
      y.val 3 (Sum.inr 1) = s * √(PhyslibElectromagnetism.Curved.Kruskal.heightSq x) ∧
        PhyslibElectromagnetism.Curved.Kruskal.diskMap y = x
```

Hypotheses:

- `hy : 0 < PhyslibElectromagnetism.Curved.Kruskal.diskSq x`
- `hz : 0 < PhyslibElectromagnetism.Curved.Kruskal.heightSq x`
- `hs : s ^ 2 = 1`

### `PhyslibElectromagnetism.Curved.Kruskal.diskPush`

Push a tangent in the (V,U,u,φ) basis forward to the disk.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.diskPush (x : SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) : PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def diskPush (x : SpaceTime 3) (v : Form) : Form :=
  let X := diskMap x X₂
  let Y := diskMap x Y₃
  let k := -x X₂ * v X₂ / (1 - x X₂ ^ 2)
  Sum.elim (fun _ => v V₀) ![v U₁,k*X-Y*v Y₃,k*Y+X*v Y₃]
```

### `PhyslibElectromagnetism.Curved.Kruskal.disk_derivative`

The proposed tangent change is the actual derivative along
every differentiable curve through the overlap.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.disk_derivative {γ : ℝ → SpaceTime}
  {v : PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis (γ t))
  (hv : ∀ (i : Fin 1 ⊕ Fin 3), HasDerivAt (fun s => (γ s).val 3 i) (v i) t)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => (PhyslibElectromagnetism.Curved.Kruskal.diskMap (γ s)).val 3 i)
    (PhyslibElectromagnetism.Curved.Kruskal.diskPush (γ t) v i) t
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis (γ t)`
- `hv : ∀ (i : Fin 1 ⊕ Fin 3), HasDerivAt (fun s => (γ s).val 3 i) (v i) t`

### `PhyslibElectromagnetism.Curved.Kruskal.twist_push`

The area form of the infinitesimal planar rotation pulls back to
(1 − u²) dφ on both hemispheres.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.twist_push {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (v : PhyslibElectromagnetism.Curved.Form) :
  (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 1) *
        PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 2) -
      (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 2) *
        PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 1) =
    (1 - x.val 3 (Sum.inr 1) ^ 2) * v (Sum.inr 2)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.meridian_push`

The radial differential in the plane pulls back to −u du.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.meridian_push {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (v : PhyslibElectromagnetism.Curved.Form) :
  (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 1) *
        PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 1) +
      (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 2) *
        PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 2) =
    -x.val 3 (Sum.inr 1) * v (Sum.inr 1)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`

### `PhyslibElectromagnetism.Curved.Kruskal.sphere_push`

Pullback of the round metric expressed using planar differentials.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.sphere_push {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x)
  (v w : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 1) *
          PhyslibElectromagnetism.Curved.Kruskal.diskPush x w (Sum.inr 1) +
        PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 2) *
          PhyslibElectromagnetism.Curved.Kruskal.diskPush x w (Sum.inr 2) +
      ((PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 1) *
              PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 1) +
            (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 2) *
              PhyslibElectromagnetism.Curved.Kruskal.diskPush x v (Sum.inr 2)) *
          ((PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 1) *
              PhyslibElectromagnetism.Curved.Kruskal.diskPush x w (Sum.inr 1) +
            (PhyslibElectromagnetism.Curved.Kruskal.diskMap x).val 3 (Sum.inr 2) *
              PhyslibElectromagnetism.Curved.Kruskal.diskPush x w (Sum.inr 2)) /
        PhyslibElectromagnetism.Curved.Kruskal.heightSq
          (PhyslibElectromagnetism.Curved.Kruskal.diskMap x) =
    v (Sum.inr 1) * w (Sum.inr 1) / (1 - x.val 3 (Sum.inr 1) ^ 2) +
      (1 - x.val 3 (Sum.inr 1) ^ 2) * v (Sum.inr 2) * w (Sum.inr 2)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.offAxis x`
