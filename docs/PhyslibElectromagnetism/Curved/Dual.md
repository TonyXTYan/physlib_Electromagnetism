# Hodge dual and the sourced Maxwell equation

Module `PhyslibElectromagnetism.Curved.Dual`, source [`PhyslibElectromagnetism/Curved/Dual.lean`](../../../PhyslibElectromagnetism/Curved/Dual.lean).

Use the orientation (t,x¹,x²,x³). The inverse metric and the volume
factor enter through the contravariant field density. Its complementary
pairs give the covariant two-form ⋆F. Read d⋆F on the four oriented
coordinate triples complementary to a single index.

### `PhyslibElectromagnetism.Curved.complement`

Complement ordered pairs using ε₀₁₂₃ = +1. The input is an
antisymmetric contravariant density, the output a covariant two-form.

```lean
def PhyslibElectromagnetism.Curved.complement (H : PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def complement (H : Tensor) : Tensor
  | .inl _, .inl _ => 0
  | .inl _, .inr i => H (space (i+1)) (space (i+2))
  | .inr i, .inl _ => -H (space (i+1)) (space (i+2))
  | .inr i, .inr j => if j = i+1 then H time (space (i+2))
    else if i = j+1 then -H time (space (j+2)) else 0
```

### `PhyslibElectromagnetism.Curved.dual`

Lorentzian Hodge star on two-forms in the chosen orientation,
with w = √(−det g) and inverse metric gi.

```lean
def PhyslibElectromagnetism.Curved.dual (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def dual (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Tensor := complement (flux w gi F x)
```

### `PhyslibElectromagnetism.Curved.exterior`

Components of dP in the basis ι_{∂ᵢ}(dt ∧ dx¹ ∧ dx² ∧ dx³).
For instance the first two entries are (dP)₁₂₃ and −(dP)₀₂₃.

```lean
def PhyslibElectromagnetism.Curved.exterior (P : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (x : SpaceTime) : PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def exterior (P : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Form
  | .inl _ => div3 (axial P) x
  | .inr i => -(∂_ time (axial P i) x + curl3 (electric P) i x)
```

### `PhyslibElectromagnetism.Curved.exterior_dual`

In any oriented chart d⋆F is minus the first-index divergence of
the raised field density. No assumption of constant metric is used.

```lean
theorem PhyslibElectromagnetism.Curved.exterior_dual (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (x : SpaceTime) (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.exterior (PhyslibElectromagnetism.Curved.dual w gi F) x j =
    -PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux w gi F) x j
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`

### `PhyslibElectromagnetism.Curved.stationary_iff_exterior`

The action equation in differential-form components, d⋆F = 4π ιⱼ vol.

```lean
theorem PhyslibElectromagnetism.Curved.stationary_iff_exterior {U : Set SpaceTime} {w : SpaceTime → ℝ}
  {gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {J : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J) :
  PhyslibElectromagnetism.Curved.stationary U w gi F J ↔
    ∀ x ∈ U,
      ∀ (j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.exterior (PhyslibElectromagnetism.Curved.dual w gi F) x j =
          4 * Real.pi * w x * J x j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J`
