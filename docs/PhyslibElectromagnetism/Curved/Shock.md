# Weak balance at a planar discontinuity

Module `PhyslibElectromagnetism.Curved.Shock`, source [`PhyslibElectromagnetism/Curved/Shock.lean`](../../../PhyslibElectromagnetism/Curved/Shock.lean).

Use τ = t, ξ = x − ct in a box −1 ≤ τ, ξ ≤ 1. On each side of ξ = 0
the density and flux are constant. Test the two terms of the conservation
law by iterated integration, taking each derivative in its own variable
first. This works for arbitrary C¹ tests vanishing on the outer boundary.
No value of the state on the interface is required.

### `PhyslibElectromagnetism.Curved.Shock.Current`

A density and its normal flux in the chosen inertial frame.

```lean
structure PhyslibElectromagnetism.Curved.Shock.Current : Type
```

Definition:

```lean
structure Current where
  density : ℝ
  flux : ℝ
```

### `PhyslibElectromagnetism.Curved.Shock.Current.normal`

Flux relative to a front moving at speed c.

```lean
def PhyslibElectromagnetism.Curved.Shock.Current.normal
  (J : PhyslibElectromagnetism.Curved.Shock.Current) (c : ℝ) : ℝ
```

Definition:

```lean
def Current.normal (J : Current) (c : ℝ) := J.flux - c * J.density
```

### `PhyslibElectromagnetism.Curved.Shock.Test`

Scalar tests with continuous first derivatives along each coordinate
line and zero trace on the outer boundary of the box.

```lean
structure PhyslibElectromagnetism.Curved.Shock.Test : Type
```

Definition:

```lean
structure Test where
  φ : ℝ → ℝ → ℝ
  time : ∀ x, ContDiff ℝ 1 (fun t => φ t x)
  space : ∀ t, ContDiff ℝ 1 (φ t)
  ends : ∀ x, φ (-1) x = 0 ∧ φ 1 x = 0
  sides : ∀ t, φ t (-1) = 0 ∧ φ t 1 = 0
```

### `PhyslibElectromagnetism.Curved.Shock.pairing`

Weak divergence paired with a test function. The minus signs put
derivatives on the test. The two half boxes have a common trace at ξ = 0.

```lean
def PhyslibElectromagnetism.Curved.Shock.pairing (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current)
  (f : PhyslibElectromagnetism.Curved.Shock.Test) : ℝ
```

Definition:

```lean
def pairing (c : ℝ) (L R : Current) (f : Test) : ℝ :=
  -(∫ x in (-1 : ℝ)..0, L.density * ∫ t in (-1 : ℝ)..1, deriv (fun s => f.φ s x) t) -
    (∫ x in (0 : ℝ)..1, R.density * ∫ t in (-1 : ℝ)..1, deriv (fun s => f.φ s x) t) -
    (∫ t in (-1 : ℝ)..1, L.normal c * ∫ x in (-1 : ℝ)..0, deriv (f.φ t) x) -
    (∫ t in (-1 : ℝ)..1, R.normal c * ∫ x in (0 : ℝ)..1, deriv (f.φ t) x)
```

### `PhyslibElectromagnetism.Curved.Shock.pairing_eq`

The weak divergence is a surface measure whose weight is the jump
of the normal flux.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.pairing_eq (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current)
  (f : PhyslibElectromagnetism.Curved.Shock.Test) :
  PhyslibElectromagnetism.Curved.Shock.pairing c L R f =
    (R.normal c - L.normal c) * ∫ (t : ℝ) in -1..1, f.φ t 0
```

### `PhyslibElectromagnetism.Curved.Shock.weak`

Conservation against all tests, including those meeting the interface.

```lean
def PhyslibElectromagnetism.Curved.Shock.weak (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current) : Prop
```

Definition:

```lean
def weak (c : ℝ) (L R : Current) := ∀ f, pairing c L R f = 0
```

### `PhyslibElectromagnetism.Curved.Shock.production`

The distributional entropy production is nonnegative.

```lean
def PhyslibElectromagnetism.Curved.Shock.production (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current) : Prop
```

Definition:

```lean
def production (c : ℝ) (L R : Current) :=
  ∀ f : Test, (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f.φ t x) → 0 ≤ pairing c L R f
```

### `PhyslibElectromagnetism.Curved.Shock.weak_iff`

Rankine–Hugoniot condition with the sign fixed by ξ = x − ct.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.weak_iff (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current) :
  PhyslibElectromagnetism.Curved.Shock.weak c L R ↔ R.normal c = L.normal c
```

### `PhyslibElectromagnetism.Curved.Shock.production_iff`

The entropy inequality is exactly the oriented flux inequality.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.production_iff (c : ℝ)
  (L R : PhyslibElectromagnetism.Curved.Shock.Current) :
  PhyslibElectromagnetism.Curved.Shock.production c L R ↔ L.normal c ≤ R.normal c
```
