# Force-free fields and ideal induction

Module `PhyslibElectromagnetism.Curved.Plasma`, source [`PhyslibElectromagnetism/Curved/Plasma.lean`](../../../PhyslibElectromagnetism/Curved/Plasma.lean).

Use the conventions of `Curved.Slice`. In an oriented coordinate chart the
contraction Fₐᵦ uᵇ gives the Lorentz force density for u = J. For u a
fluid four-velocity its vanishing says the electric field measured by the
fluid is zero. This is the ideal conductivity condition, distinct from
vanishing force on the current. Neither assumes a model for the fluid
pressure or density.

The split contraction and induction equation use the coordinate alternating
symbol. Lengths and subluminal speeds in the drift results refer specifically
to an oriented local orthonormal frame with c = 1. For example, perpendicular
unit electric and twice-unit magnetic fields give drift speed 1/2.

### `PhyslibElectromagnetism.Curved.Plasma.spatial`

Spatial components of a four-vector.

```lean
def PhyslibElectromagnetism.Curved.Plasma.spatial (u : PhyslibElectromagnetism.Curved.Form) : Fin 3 → ℝ
```

Definition:

```lean
def spatial (u : Form) : Vec := fun i => u (space i)
```

### `PhyslibElectromagnetism.Curved.Plasma.e`

Electric components of a two-form.

```lean
def PhyslibElectromagnetism.Curved.Plasma.e (F : PhyslibElectromagnetism.Curved.Tensor) : Fin 3 → ℝ
```

Definition:

```lean
def e (F : Tensor) : Vec := fun i => F (space i) time
```

### `PhyslibElectromagnetism.Curved.Plasma.b`

Magnetic flux components of a two-form.

```lean
def PhyslibElectromagnetism.Curved.Plasma.b (F : PhyslibElectromagnetism.Curved.Tensor) : Fin 3 → ℝ
```

Definition:

```lean
def b (F : Tensor) : Vec := fun i => F (space (i+1)) (space (i+2))
```

### `PhyslibElectromagnetism.Curved.Plasma.force`

Lorentz force covector for a contravariant current u.

```lean
def PhyslibElectromagnetism.Curved.Plasma.force (F : PhyslibElectromagnetism.Curved.Tensor)
  (u : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def force (F : Tensor) (u : Form) (i : Idx) : ℝ := ∑ j, F i j * u j
```

### `PhyslibElectromagnetism.Curved.Plasma.power`

The time component is minus the power delivered to the charges.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.power {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i) :
  PhyslibElectromagnetism.Curved.Plasma.force F u PhyslibElectromagnetism.Curved.Slice.time =
    -(PhyslibElectromagnetism.Curved.Plasma.e F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.spatial u)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`

### `PhyslibElectromagnetism.Curved.Plasma.spatial_force`

The three spatial components give the charge and magnetic forces.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.spatial_force {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i) :
  PhyslibElectromagnetism.Curved.Plasma.spatial (PhyslibElectromagnetism.Curved.Plasma.force F u) =
    u PhyslibElectromagnetism.Curved.Slice.time • PhyslibElectromagnetism.Curved.Plasma.e F +
      (crossProduct (PhyslibElectromagnetism.Curved.Plasma.spatial u))
        (PhyslibElectromagnetism.Curved.Plasma.b F)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`

### `PhyslibElectromagnetism.Curved.Plasma.force_free_iff`

Exact split of the force-free condition Fₐᵦ Jᵇ = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.force_free_iff {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i) :
  PhyslibElectromagnetism.Curved.Plasma.force F u = 0 ↔
    PhyslibElectromagnetism.Curved.Plasma.e F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.spatial u =
        0 ∧
      u PhyslibElectromagnetism.Curved.Slice.time • PhyslibElectromagnetism.Curved.Plasma.e F +
          (crossProduct (PhyslibElectromagnetism.Curved.Plasma.spatial u))
            (PhyslibElectromagnetism.Curved.Plasma.b F) =
        0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`

### `PhyslibElectromagnetism.Curved.Plasma.degenerate`

A force-free current with nonzero charge density forces E · B = 0.
A neutral or zero current alone does not imply this degeneracy.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.degenerate {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (hf : PhyslibElectromagnetism.Curved.Plasma.force F u = 0)
  (hρ : u PhyslibElectromagnetism.Curved.Slice.time ≠ 0) :
  PhyslibElectromagnetism.Curved.Plasma.e F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.b F = 0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hf : PhyslibElectromagnetism.Curved.Plasma.force F u = 0`
- `hρ : u PhyslibElectromagnetism.Curved.Slice.time ≠ 0`

### `PhyslibElectromagnetism.Curved.Plasma.velocity`

Coordinate three-velocity, assuming a nonzero temporal component.

```lean
def PhyslibElectromagnetism.Curved.Plasma.velocity (u : PhyslibElectromagnetism.Curved.Form) : Fin 3 → ℝ
```

Definition:

```lean
def velocity (u : Form) : Vec := (u time)⁻¹ • spatial u
```

### `PhyslibElectromagnetism.Curved.Plasma.ideal_electric`

Ideal conductivity implies E = −v × B in coordinate variables.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.ideal_electric {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (hi : PhyslibElectromagnetism.Curved.Plasma.force F u = 0)
  (ht : u PhyslibElectromagnetism.Curved.Slice.time ≠ 0) :
  PhyslibElectromagnetism.Curved.Plasma.e F =
    -(crossProduct (PhyslibElectromagnetism.Curved.Plasma.velocity u))
        (PhyslibElectromagnetism.Curved.Plasma.b F)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hi : PhyslibElectromagnetism.Curved.Plasma.force F u = 0`
- `ht : u PhyslibElectromagnetism.Curved.Slice.time ≠ 0`

### `PhyslibElectromagnetism.Curved.Plasma.drift`

Perpendicular drift in an orthonormal frame.

```lean
def PhyslibElectromagnetism.Curved.Plasma.drift (E B : Fin 3 → ℝ) : Fin 3 → ℝ
```

Definition:

```lean
def drift (E B : Vec) : Vec := (B ⬝ᵥ B)⁻¹ • (E ⨯₃ B)
```

### `PhyslibElectromagnetism.Curved.Plasma.current_split`

Force balance fixes the entire current perpendicular to a nonzero
magnetic field. The parallel current is retained explicitly.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.current_split {F : PhyslibElectromagnetism.Curved.Tensor}
  {u : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (hf : PhyslibElectromagnetism.Curved.Plasma.force F u = 0)
  (hb :
    PhyslibElectromagnetism.Curved.Plasma.b F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.b F ≠ 0) :
  PhyslibElectromagnetism.Curved.Plasma.spatial u =
    u PhyslibElectromagnetism.Curved.Slice.time •
        PhyslibElectromagnetism.Curved.Plasma.drift (PhyslibElectromagnetism.Curved.Plasma.e F)
          (PhyslibElectromagnetism.Curved.Plasma.b F) +
      (PhyslibElectromagnetism.Curved.Plasma.spatial u ⬝ᵥ
            PhyslibElectromagnetism.Curved.Plasma.b F /
          PhyslibElectromagnetism.Curved.Plasma.b F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.b F) •
        PhyslibElectromagnetism.Curved.Plasma.b F
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hf : PhyslibElectromagnetism.Curved.Plasma.force F u = 0`
- `hb : PhyslibElectromagnetism.Curved.Plasma.b F ⬝ᵥ PhyslibElectromagnetism.Curved.Plasma.b F ≠ 0`

### `PhyslibElectromagnetism.Curved.Plasma.drift_ideal`

An ideal transport velocity exists for magnetically dominated,
degenerate fields. Its squared speed is E²/B² in an orthonormal frame.
Adding a field-parallel velocity would leave the induction equation unchanged.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.drift_ideal (E B : Fin 3 → ℝ) (he : E ⬝ᵥ B = 0)
  (hm : E ⬝ᵥ E < B ⬝ᵥ B) :
  E + (crossProduct (PhyslibElectromagnetism.Curved.Plasma.drift E B)) B = 0 ∧
    PhyslibElectromagnetism.Curved.Plasma.drift E B ⬝ᵥ
          PhyslibElectromagnetism.Curved.Plasma.drift E B =
        E ⬝ᵥ E / B ⬝ᵥ B ∧
      PhyslibElectromagnetism.Curved.Plasma.drift E B ⬝ᵥ
          PhyslibElectromagnetism.Curved.Plasma.drift E B <
        1
```

Hypotheses:

- `he : E ⬝ᵥ B = 0`
- `hm : E ⬝ᵥ E < B ⬝ᵥ B`

### `PhyslibElectromagnetism.Curved.Plasma.induction`

Ideal induction from dF = 0 and the covariant perfect-conductor law.
B is the coordinate flux density, so lapse and shift need not be constant.
The transport velocity is uⁱ/u⁰.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.induction
  {P : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : SpaceTime → PhyslibElectromagnetism.Curved.Form} {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), P y i j = -P y j i)
  (h : PhyslibElectromagnetism.Curved.closed P x)
  (hi :
    ∀ᶠ (y : SpaceTime) in nhds x,
      PhyslibElectromagnetism.Curved.Plasma.force (P y) (U y) = 0 ∧
        U y PhyslibElectromagnetism.Curved.Slice.time ≠ 0)
  (i : Fin 3) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
      (PhyslibElectromagnetism.Curved.Slice.axial P i) x =
    PhyslibElectromagnetism.Curved.Slice.curl3
      (fun j y =>
        (crossProduct (PhyslibElectromagnetism.Curved.Plasma.velocity (U y)))
          (PhyslibElectromagnetism.Curved.Plasma.b (P y)) j)
      i x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), P y i j = -P y j i`
- `h : PhyslibElectromagnetism.Curved.closed P x`
- `hi : ∀ᶠ (y : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Plasma.force (P y) (U y) = 0 ∧ U y PhyslibElectromagnetism.Curved.Slice.time ≠ 0`

### `PhyslibElectromagnetism.Curved.Plasma.induction_flux`

The induction equation in conservative flux form. The antisymmetry
of vⁱ Bʲ − vʲ Bⁱ is the source of the magnetic constraint cancellation.

```lean
theorem PhyslibElectromagnetism.Curved.Plasma.induction_flux
  {P : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : SpaceTime → PhyslibElectromagnetism.Curved.Form} {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), P y i j = -P y j i)
  (h : PhyslibElectromagnetism.Curved.closed P x)
  (hi :
    ∀ᶠ (y : SpaceTime) in nhds x,
      PhyslibElectromagnetism.Curved.Plasma.force (P y) (U y) = 0 ∧
        U y PhyslibElectromagnetism.Curved.Slice.time ≠ 0)
  (i : Fin 3) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
      (PhyslibElectromagnetism.Curved.Slice.axial P i) x =
    ∑ j,
      SpaceTime.deriv (PhyslibElectromagnetism.Curved.Slice.space j)
        (fun y =>
          PhyslibElectromagnetism.Curved.Plasma.velocity (U y) i *
              PhyslibElectromagnetism.Curved.Slice.axial P j y -
            PhyslibElectromagnetism.Curved.Plasma.velocity (U y) j *
              PhyslibElectromagnetism.Curved.Slice.axial P i y)
        x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), P y i j = -P y j i`
- `h : PhyslibElectromagnetism.Curved.closed P x`
- `hi : ∀ᶠ (y : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Plasma.force (P y) (U y) = 0 ∧ U y PhyslibElectromagnetism.Curved.Slice.time ≠ 0`
