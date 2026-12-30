# Completeness of the polynomial factors

Module `PhyslibElectromagnetism.Curved.LegendreSpan`, source [`PhyslibElectromagnetism/Curved/LegendreSpan.lean`](../../../PhyslibElectromagnetism/Curved/LegendreSpan.lean).

Multiply by x = cos θ and use the fixed-order degree recurrence.
Every moment of a continuous functional annihilating all derivatives
must vanish. Weierstrass approximation then gives uniqueness on the
closed polar interval. This step is independent of the area weight.

### `PhyslibElectromagnetism.Curved.Angular.Latitude`

Closed interval of the vertical coordinate on the unit sphere.

```lean
abbrev PhyslibElectromagnetism.Curved.Angular.Latitude : Set ℝ
```

Definition:

```lean
abbrev Latitude := Icc (-1 : ℝ) 1
```

### `PhyslibElectromagnetism.Curved.Angular.poly`

Restrict a polynomial derivative to the full polar interval.

```lean
def PhyslibElectromagnetism.Curved.Angular.poly (l k : ℕ) :
  C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℝ)
```

Definition:

```lean
def poly (l k : ℕ) : C(Latitude, ℝ) :=
  ⟨fun x => D l k x, (D_smooth l k 0).continuous.comp continuous_subtype_val⟩
```

### `PhyslibElectromagnetism.Curved.Angular.vertical`

The coordinate function on the polar interval.

```lean
def PhyslibElectromagnetism.Curved.Angular.vertical :
  C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℝ)
```

Definition:

```lean
def vertical : C(Latitude, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
```

### `PhyslibElectromagnetism.Curved.Angular.moments`

Vanishing on the fixed-order degree sequence forces every
monomial moment to vanish.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.moments {k : ℕ}
  (T : C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℝ) →L[ℝ] ℂ)
  (h : ∀ (n : ℕ), T (PhyslibElectromagnetism.Curved.Angular.poly (k + n) k) = 0) (m : ℕ) :
  T (PhyslibElectromagnetism.Curved.Angular.vertical ^ m) = 0
```

Hypotheses:

- `h : ∀ (n : ℕ), T (PhyslibElectromagnetism.Curved.Angular.poly (k + n) k) = 0`

### `PhyslibElectromagnetism.Curved.Angular.total`

The polynomial factors of all degrees ℓ ≥ k form a total
family for continuous linear tests at each fixed order.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.total {k : ℕ}
  (T : C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℝ) →L[ℝ] ℂ)
  (h : ∀ (n : ℕ), T (PhyslibElectromagnetism.Curved.Angular.poly (k + n) k) = 0)
  (f : C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℝ)) : T f = 0
```

Hypotheses:

- `h : ∀ (n : ℕ), T (PhyslibElectromagnetism.Curved.Angular.poly (k + n) k) = 0`
