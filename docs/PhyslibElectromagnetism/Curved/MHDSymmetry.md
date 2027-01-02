# Equivalence of the symmetrised principal equations

Module `PhyslibElectromagnetism.Curved.MHDSymmetry`, source [`PhyslibElectromagnetism/Curved/MHDSymmetry.lean`](../../../PhyslibElectromagnetism/Curved/MHDSymmetry.lean).

Testing with all amplitudes recovers each original principal equation.
The velocity and magnetic tests may be chosen equal to the equation
residuals. The construction retains the zero-frequency modes.

### `PhyslibElectromagnetism.Curved.MHD.mode_iff`

The symmetric pair represents the entire principal system, including
the stationary entropy mode.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.mode_iff {U : PhyslibElectromagnetism.Curved.MHD.Background}
  {n : PhyslibElectromagnetism.Curved.MHD.Vec} {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  {σ : ℝ} :
  PhyslibElectromagnetism.Curved.MHD.Mode U n A σ ↔
    ∀ (D : PhyslibElectromagnetism.Curved.MHD.Amplitude),
      σ * PhyslibElectromagnetism.Curved.MHD.energy U D A =
        PhyslibElectromagnetism.Curved.MHD.transport U n D A
```

### `PhyslibElectromagnetism.Curved.MHD.Columns`

Eight components in pressure, velocity, magnetic, entropy order.

```lean
abbrev PhyslibElectromagnetism.Curved.MHD.Columns : Type
```

Definition:

```lean
abbrev Columns := ℝ × Vec × Vec × ℝ
```

### `PhyslibElectromagnetism.Curved.MHD.decode`

Convert a column of the linear system to its physical amplitude.

```lean
def PhyslibElectromagnetism.Curved.MHD.decode (u : PhyslibElectromagnetism.Curved.MHD.Columns) :
  PhyslibElectromagnetism.Curved.MHD.Amplitude
```

Definition:

```lean
def decode (u : Columns) : Amplitude := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2⟩
```

### `PhyslibElectromagnetism.Curved.MHD.active`

A nonzero column yields a nontrivial amplitude.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.active {u : PhyslibElectromagnetism.Curved.MHD.Columns}
  (h : u ≠ 0) :
  PhyslibElectromagnetism.Curved.MHD.Active (PhyslibElectromagnetism.Curved.MHD.decode u)
```

Hypotheses:

- `h : u ≠ 0`

### `PhyslibElectromagnetism.Curved.MHD.energy_add`

Additivity of the time form in its first variable.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.energy_add (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (u v z : PhyslibElectromagnetism.Curved.MHD.Columns) :
  PhyslibElectromagnetism.Curved.MHD.energy U (PhyslibElectromagnetism.Curved.MHD.decode (u + v))
      (PhyslibElectromagnetism.Curved.MHD.decode z) =
    PhyslibElectromagnetism.Curved.MHD.energy U (PhyslibElectromagnetism.Curved.MHD.decode u)
        (PhyslibElectromagnetism.Curved.MHD.decode z) +
      PhyslibElectromagnetism.Curved.MHD.energy U (PhyslibElectromagnetism.Curved.MHD.decode v)
        (PhyslibElectromagnetism.Curved.MHD.decode z)
```

### `PhyslibElectromagnetism.Curved.MHD.energy_scale`

Homogeneity of the time form.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.energy_scale (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (r : ℝ) (u z : PhyslibElectromagnetism.Curved.MHD.Columns) :
  PhyslibElectromagnetism.Curved.MHD.energy U (PhyslibElectromagnetism.Curved.MHD.decode (r • u))
      (PhyslibElectromagnetism.Curved.MHD.decode z) =
    r *
      PhyslibElectromagnetism.Curved.MHD.energy U (PhyslibElectromagnetism.Curved.MHD.decode u)
        (PhyslibElectromagnetism.Curved.MHD.decode z)
```

### `PhyslibElectromagnetism.Curved.MHD.transport_add`

Additivity of the flux form in its first variable.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.transport_add (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec)
  (u v z : PhyslibElectromagnetism.Curved.MHD.Columns) :
  PhyslibElectromagnetism.Curved.MHD.transport U n
      (PhyslibElectromagnetism.Curved.MHD.decode (u + v))
      (PhyslibElectromagnetism.Curved.MHD.decode z) =
    PhyslibElectromagnetism.Curved.MHD.transport U n (PhyslibElectromagnetism.Curved.MHD.decode u)
        (PhyslibElectromagnetism.Curved.MHD.decode z) +
      PhyslibElectromagnetism.Curved.MHD.transport U n (PhyslibElectromagnetism.Curved.MHD.decode v)
        (PhyslibElectromagnetism.Curved.MHD.decode z)
```

### `PhyslibElectromagnetism.Curved.MHD.transport_scale`

Homogeneity of the flux form.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.transport_scale
  (U : PhyslibElectromagnetism.Curved.MHD.Background) (n : PhyslibElectromagnetism.Curved.MHD.Vec)
  (r : ℝ) (u z : PhyslibElectromagnetism.Curved.MHD.Columns) :
  PhyslibElectromagnetism.Curved.MHD.transport U n
      (PhyslibElectromagnetism.Curved.MHD.decode (r • u))
      (PhyslibElectromagnetism.Curved.MHD.decode z) =
    r *
      PhyslibElectromagnetism.Curved.MHD.transport U n (PhyslibElectromagnetism.Curved.MHD.decode u)
        (PhyslibElectromagnetism.Curved.MHD.decode z)
```
