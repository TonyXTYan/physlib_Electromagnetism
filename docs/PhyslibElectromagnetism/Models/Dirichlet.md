# Electrostatic Dirichlet data

Module `PhyslibElectromagnetism.Models.Dirichlet`, source [`PhyslibElectromagnetism/Models/Dirichlet.lean`](../../../PhyslibElectromagnetism/Models/Dirichlet.lean).

For a planar stack use absolute permittivities and SI lengths. For a square
mesh in a uniform dielectric the stencil is four times the centre minus
its neighbours, with right side h²ρ/ε in volts. An electrode is a fixed
node. The finite index type includes the outer boundary.

### `PhyslibElectromagnetism.Dirichlet.stack`

Boundary voltages determine the first displacement uniquely. W is the
sum of width/ε, B its weighted sum of cumulative free sheet charges per
area. Layer i has displacement D plus its cumulative charge.

```lean
theorem PhyslibElectromagnetism.Dirichlet.stack (W B left right D : ℝ) (hw : 0 < W) :
  W * D + B = left - right ↔ D = (left - right - B) / W
```

Hypotheses:

- `hw : 0 < W`

### `PhyslibElectromagnetism.Dirichlet.layer_energy`

Signed field energy per area difference under a change d in the
first displacement, for one layer of weight w and initial displacement D.

```lean
theorem PhyslibElectromagnetism.Dirichlet.layer_energy (w D d : ℝ) :
  w * (D + d) ^ 2 / 2 - w * D ^ 2 / 2 = d * (w * D) + w * d ^ 2 / 2
```

### `PhyslibElectromagnetism.Dirichlet.barrier`

A positive comparison function for columns 0 through N.

```lean
def PhyslibElectromagnetism.Dirichlet.barrier (N x : ℝ) : ℝ
```

Definition:

```lean
def barrier (N x : ℝ) := 1+x*(N-x)/2
```

### `PhyslibElectromagnetism.Dirichlet.barrier_stencil`

Its two vertical neighbours have the same value, leaving unit stencil.

```lean
theorem PhyslibElectromagnetism.Dirichlet.barrier_stencil (N x : ℝ) :
  4 * PhyslibElectromagnetism.Dirichlet.barrier N x -
      (PhyslibElectromagnetism.Dirichlet.barrier N (x - 1) +
            PhyslibElectromagnetism.Dirichlet.barrier N (x + 1) +
          PhyslibElectromagnetism.Dirichlet.barrier N x +
        PhyslibElectromagnetism.Dirichlet.barrier N x) =
    1
```

### `PhyslibElectromagnetism.Dirichlet.residual_bound`

A posteriori absolute error bound and uniqueness at zero residual.
Take e to be the difference from any exact discrete solution, zero on
fixed nodes. At each remaining node require the four neighbours and a
unit-stencil positive barrier w (e.g. barrier N x). The zero function
with zero data is an example. No continuum truncation error is included.

```lean
theorem PhyslibElectromagnetism.Dirichlet.residual_bound {I : Type} [Fintype I] (e w : I → ℝ) («δ» : ℝ)
  (hd : 0 ≤ «δ») (hw : ∀ (i : I), 0 < w i)
  (rows :
    ∀ (i : I),
      e i = 0 ∨
        ∃ a b c d,
          4 * w i - (w a + w b + w c + w d) = 1 ∧ |4 * e i - (e a + e b + e c + e d)| ≤ «δ»)
  (j : I) : |e j| ≤ «δ» * w j
```

Hypotheses:

- `hd : 0 ≤ «δ»`
- `hw : ∀ (i : I), 0 < w i`
- `rows : ∀ (i : I), e i = 0 ∨ ∃ a b c d, 4 * w i - (w a + w b + w c + w d) = 1 ∧ |4 * e i - (e a + e b + e c + e d)| ≤ «δ»`
