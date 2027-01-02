# Inverse metric and complementary density at the horizon

Module `PhyslibElectromagnetism.Curved.HorizonDensity`, source [`PhyslibElectromagnetism/Curved/HorizonDensity.lean`](../../../PhyslibElectromagnetism/Curved/HorizonDensity.lean).

Raising the two indices in the lowering identity recovers the
electromagnetic flux. The complementary density of a closed two-form
is divergence-free by magnetic Gauss and Faraday.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.entries`

Forget matrix operations and keep the components.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.entries
  (B : Matrix PhyslibElectromagnetism.Curved.Idx PhyslibElectromagnetism.Curved.Idx ℝ) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def entries (B : Matrix Idx Idx ℝ) : Tensor := fun i j => B i j
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.inverse`

The actual inverse of the extended covariant metric matrix.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.inverse (M a h : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def inverse (M a h : ℝ) (x : SpaceTime 3) : Tensor := entries (Matrix.of (bridge M a h x))⁻¹
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.undo`

Raising both indices with the inverse matrix cancels lowering
both indices with any nonsingular metric.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.undo
  (B F : PhyslibElectromagnetism.Curved.Tensor) (h : (Matrix.of B).det ≠ 0) :
  PhyslibElectromagnetism.Curved.raise
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.entries (Matrix.of B)⁻¹)
      (PhyslibElectromagnetism.Curved.raise B F) =
    F
```

Hypotheses:

- `h : (Matrix.of B).det ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.recover`

Signed flux for the two physical profiles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.recover {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) (f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (h ^ 2 + a ^ 2) / (h - M) * PhyslibElectromagnetism.Curved.Kruskal.scale a h x *
      PhyslibElectromagnetism.Curved.raise
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.inverse M a h x)
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x f b) i j =
    PhyslibElectromagnetism.Curved.complement
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x b (-f)) i j
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.conserved`

Closed two-forms give conserved complementary densities in the
coordinate orientation.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.conserved {x : SpaceTime}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (hc : PhyslibElectromagnetism.Curved.closed F x) (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.divergence
      (fun y => PhyslibElectromagnetism.Curved.complement (F y)) x j =
    0
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`
- `hc : PhyslibElectromagnetism.Curved.closed F x`
