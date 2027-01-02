# Relativistic fluid momentum and spatial stress in a local frame

Module `PhyslibElectromagnetism.Curved.MHDFrame`, source [`PhyslibElectromagnetism/Curved/MHDFrame.lean`](../../../PhyslibElectromagnetism/Curved/MHDFrame.lean).

Use an oriented orthonormal frame of signature (−,+,+,+), c = 1,
Gaussian charge and E = B × v. Recover the full momentum and spatial
flux of the ideal magnetofluid from the covariant total stress. Neither
the velocity nor the magnetic field is confined to a coordinate axis.

### `PhyslibElectromagnetism.Curved.MHD.Vec`

Spatial vectors in the oriented orthonormal frame.

```lean
abbrev PhyslibElectromagnetism.Curved.MHD.Vec : Type
```

Definition:

```lean
abbrev Vec := Fin 3 → ℝ
```

### `PhyslibElectromagnetism.Curved.MHD.tensor`

Covariant Faraday tensor with lab components E and B.

```lean
def PhyslibElectromagnetism.Curved.MHD.tensor (E B : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def tensor (E B : Vec) : Tensor :=
  Sum.elim (fun _ => Sum.elim (fun _ => 0) (fun j => -E j))
    (fun i => Sum.elim (fun _ => E i)
      (fun j => if j = i+1 then B (i+2) else if j = i+2 then -B (i+1) else 0))
```

### `PhyslibElectromagnetism.Curved.MHD.velocity`

Contravariant four-velocity with time component W and lab speed v.

```lean
def PhyslibElectromagnetism.Curved.MHD.velocity (W : ℝ) (v : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def velocity (W : ℝ) (v : Vec) : Form := Sum.elim (fun _ => W) (fun i => W * v i)
```

### `PhyslibElectromagnetism.Curved.MHD.lower`

The lowered four-velocity in this frame.

```lean
def PhyslibElectromagnetism.Curved.MHD.lower (W : ℝ) (v : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def lower (W : ℝ) (v : Vec) : Form := Sum.elim (fun _ => -W) (fun i => W * v i)
```

### `PhyslibElectromagnetism.Curved.MHD.components`

Recover the lab fields from their two-form.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.components (E B : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.Plasma.e (PhyslibElectromagnetism.Curved.MHD.tensor E B) = E ∧
    PhyslibElectromagnetism.Curved.Plasma.b (PhyslibElectromagnetism.Curved.MHD.tensor E B) = B
```

### `PhyslibElectromagnetism.Curved.MHD.skew`

Antisymmetry holds independently of conductivity.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.skew (E B : PhyslibElectromagnetism.Curved.MHD.Vec)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.MHD.tensor E B i j =
    -PhyslibElectromagnetism.Curved.MHD.tensor E B j i
```

### `PhyslibElectromagnetism.Curved.MHD.ideal`

Ideal Ohm law for arbitrary motion and field.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.ideal (W : ℝ) (v B : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.Plasma.force
      (PhyslibElectromagnetism.Curved.MHD.tensor ((crossProduct B) v) B)
      (PhyslibElectromagnetism.Curved.MHD.velocity W v) =
    0
```

### `PhyslibElectromagnetism.Curved.MHD.total`

Total stress from the perfect fluid and the Maxwell tensor.

```lean
def PhyslibElectromagnetism.Curved.MHD.total (e p W : ℝ)
  (v E B : PhyslibElectromagnetism.Curved.MHD.Vec) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def total (e p W : ℝ) (v E B : Vec) (i j : Idx) :=
  Fluid.perfect Fluid.eta (lower W v) e p i j + stress Fluid.eta Fluid.eta (tensor E B) i j
```

### `PhyslibElectromagnetism.Curved.MHD.momentum`

Momentum density includes the electromagnetic Poynting momentum.

```lean
def PhyslibElectromagnetism.Curved.MHD.momentum (e p W : ℝ)
  (v E B : PhyslibElectromagnetism.Curved.MHD.Vec) (j : Fin 3) : ℝ
```

Definition:

```lean
def momentum (e p W : ℝ) (v E B : Vec) (j : Fin 3) :=
  (e+p) * W^2 * v j + (E ⨯₃ B) j / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.flux`

Spatial momentum flux including both magnetic and electric tension.

```lean
def PhyslibElectromagnetism.Curved.MHD.flux (e p W : ℝ) (v E B : PhyslibElectromagnetism.Curved.MHD.Vec)
  (i j : Fin 3) : ℝ
```

Definition:

```lean
def flux (e p W : ℝ) (v E B : Vec) (i j : Fin 3) :=
  (e+p) * W^2 * v i * v j +
    (if i = j then p + (E ⬝ᵥ E + B ⬝ᵥ B) / (8*π) else 0) -
      (E i * E j + B i * B j) / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.square`

The Maxwell invariant in lab coordinates.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.square (E B : PhyslibElectromagnetism.Curved.MHD.Vec) :
  PhyslibElectromagnetism.Curved.invariant PhyslibElectromagnetism.Curved.Fluid.eta
      (PhyslibElectromagnetism.Curved.MHD.tensor E B) =
    2 * (B ⬝ᵥ B - E ⬝ᵥ E)
```

### `PhyslibElectromagnetism.Curved.MHD.momentum_eq`

Mixed time-space row of the physical stress.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.momentum_eq (e p W : ℝ)
  (v E B : PhyslibElectromagnetism.Curved.MHD.Vec) (j : Fin 3) :
  -PhyslibElectromagnetism.Curved.MHD.total e p W v E B PhyslibElectromagnetism.Curved.Slice.time
        (PhyslibElectromagnetism.Curved.Slice.space j) =
    PhyslibElectromagnetism.Curved.MHD.momentum e p W v E B j
```

### `PhyslibElectromagnetism.Curved.MHD.flux_eq`

Every component of the spatial stress agrees with its lab flux.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.flux_eq (e p W : ℝ)
  (v E B : PhyslibElectromagnetism.Curved.MHD.Vec) (i j : Fin 3) :
  PhyslibElectromagnetism.Curved.MHD.total e p W v E B
      (PhyslibElectromagnetism.Curved.Slice.space i)
      (PhyslibElectromagnetism.Curved.Slice.space j) =
    PhyslibElectromagnetism.Curved.MHD.flux e p W v E B i j
```

### `PhyslibElectromagnetism.Curved.MHD.induction`

Faraday flux across a plane with normal n. It is the contraction
of the conservative induction flux in Plasma.induction_flux.

```lean
def PhyslibElectromagnetism.Curved.MHD.induction (n v B : PhyslibElectromagnetism.Curved.MHD.Vec)
  (j : Fin 3) : ℝ
```

Definition:

```lean
def induction (n v B : Vec) := fun j => (n ⬝ᵥ v) * B j - (n ⬝ᵥ B) * v j
```

### `PhyslibElectromagnetism.Curved.MHD.induction_eq`

Explicit relation to the antisymmetric two-index flux.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.induction_eq (n v B : PhyslibElectromagnetism.Curved.MHD.Vec)
  (j : Fin 3) :
  PhyslibElectromagnetism.Curved.MHD.induction n v B j = ∑ i, n i * (v i * B j - v j * B i)
```
