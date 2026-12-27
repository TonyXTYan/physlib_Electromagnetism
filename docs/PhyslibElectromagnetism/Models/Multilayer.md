# Lossless characteristic matrices

Module `PhyslibElectromagnetism.Models.Multilayer`, source [`PhyslibElectromagnetism/Models/Multilayer.lean`](../../../PhyslibElectromagnetism/Models/Multilayer.lean).

Use exp(+iωt) with the normal along +z. A planar layer transfers the
tangential state (E, −i H) from right to left. H denotes the signed
impedance-scaled companion, −Z₀ Hₓ for TE and Z₀ Hᵧ for TM. Both channels
are in V/m. With peak phasors, the mean normal flux is Re(E H*)/(2 Z₀).
The results apply to real transfer coefficients and phase-matched interfaces
with continuous tangential fields and no sheet sources.

### `PhyslibElectromagnetism.Multilayer.Block`

Real entries mapping the two-component state across a layer.

```lean
structure PhyslibElectromagnetism.Multilayer.Block : Type
```

Definition:

```lean
structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
```

### `PhyslibElectromagnetism.Multilayer.Block.join`

Ordered product with the first layer on the left.

```lean
def PhyslibElectromagnetism.Multilayer.Block.join (m n : PhyslibElectromagnetism.Multilayer.Block) :
  PhyslibElectromagnetism.Multilayer.Block
```

Definition:

```lean
noncomputable def Block.join (m n : Block) : Block :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d, m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩
```

### `PhyslibElectromagnetism.Multilayer.Block.det`

Determinant of the transfer block.

```lean
def PhyslibElectromagnetism.Multilayer.Block.det (m : PhyslibElectromagnetism.Multilayer.Block) : ℝ
```

Definition:

```lean
noncomputable def Block.det (m : Block) : ℝ := m.a*m.d - m.b*m.c
```

### `PhyslibElectromagnetism.Multilayer.propagating`

Homogeneous layer with real phase δ in radians and dimensionless
wave admittance Y. The propagating model requires Y ≠ 0.

```lean
def PhyslibElectromagnetism.Multilayer.propagating («δ» Y : ℝ) :
  PhyslibElectromagnetism.Multilayer.Block
```

Definition:

```lean
noncomputable def propagating (δ Y : ℝ) : Block :=
  ⟨cos δ, -sin δ / Y, Y * sin δ, cos δ⟩
```

### `PhyslibElectromagnetism.Multilayer.propagating_det`

A real phase and nonzero real wave admittance give unit determinant.

```lean
theorem PhyslibElectromagnetism.Multilayer.propagating_det («δ» Y : ℝ) (h : Y ≠ 0) :
  (PhyslibElectromagnetism.Multilayer.propagating «δ» Y).det = 1
```

Hypotheses:

- `h : Y ≠ 0`

### `PhyslibElectromagnetism.Multilayer.join_det`

Combining layers multiplies their determinants.

```lean
theorem PhyslibElectromagnetism.Multilayer.join_det (m n : PhyslibElectromagnetism.Multilayer.Block) :
  (m.join n).det = m.det * n.det
```

### `PhyslibElectromagnetism.Multilayer.flux`

For a unit-determinant real stack, transferring the electric quadratures
x,y and signed magnetic quadratures u,v preserves Re(E H*) for any incident
and reflected superposition.

```lean
theorem PhyslibElectromagnetism.Multilayer.flux (m : PhyslibElectromagnetism.Multilayer.Block)
  (hm : m.det = 1) (x y u v : ℝ) :
  (m.a * x + m.b * v) * (m.d * u - m.c * y) + (m.a * y - m.b * u) * (m.c * x + m.d * v) =
    x * u + y * v
```

Hypotheses:

- `hm : m.det = 1`
