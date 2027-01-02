# Polar Hilbert space and normalised harmonics

Module `PhyslibElectromagnetism.Curved.PolarSpace`, source [`PhyslibElectromagnetism/Curved/PolarSpace.lean`](../../../PhyslibElectromagnetism/Curved/PolarSpace.lean).

The polar measure is Lebesgue dx on [−1,1]. It has full support
and gives no mass to the two poles. The normalisation comes from the
actual L² norm of the nonzero associated Legendre function.

### `PhyslibElectromagnetism.Curved.Angular.latMeasure`

The polar part of spherical area measure, with mass two.

```lean
abbrev PhyslibElectromagnetism.Curved.Angular.latMeasure :
  MeasureTheory.Measure { x // x ∈ PhyslibElectromagnetism.Curved.Angular.Latitude }
```

Definition:

```lean
abbrev latMeasure := Measure.comap (Subtype.val : Latitude → ℝ) volume
```

### `PhyslibElectromagnetism.Curved.Angular.finite_latMeasure`

The closed polar interval has finite measure.

```lean
instance PhyslibElectromagnetism.Curved.Angular.finite_latMeasure :
  MeasureTheory.IsFiniteMeasure PhyslibElectromagnetism.Curved.Angular.latMeasure
```

### `PhyslibElectromagnetism.Curved.Angular.positive_latMeasure`

The open sets in the polar interval have positive measure whenever
nonempty, including neighbourhoods of the poles.

```lean
instance PhyslibElectromagnetism.Curved.Angular.positive_latMeasure :
  PhyslibElectromagnetism.Curved.Angular.latMeasure.IsOpenPosMeasure
```

### `PhyslibElectromagnetism.Curved.Angular.weight_ae`

The poles are null, so the angular weight is invertible almost everywhere.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.weight_ae (k : ℕ) :
  ∀ᵐ (x :
    ↑PhyslibElectromagnetism.Curved.Angular.Latitude) ∂PhyslibElectromagnetism.Curved.Angular.latMeasure,
    (-√(1 - ↑x ^ 2)) ^ k ≠ 0
```

### `PhyslibElectromagnetism.Curved.Angular.Polar`

Complex polar data in area measure.

```lean
abbrev PhyslibElectromagnetism.Curved.Angular.Polar :
  AddSubgroup
    ({ x //
        x ∈
          PhyslibElectromagnetism.Curved.Angular.Latitude } →ₘ[PhyslibElectromagnetism.Curved.Angular.latMeasure]
      ℂ)
```

Definition:

```lean
abbrev Polar := Lp ℂ 2 latMeasure
```

### `PhyslibElectromagnetism.Curved.Angular.angularPart`

The continuous representative on the closed interval.

```lean
def PhyslibElectromagnetism.Curved.Angular.angularPart (l k : ℕ) :
  C(↑PhyslibElectromagnetism.Curved.Angular.Latitude, ℂ)
```

Definition:

```lean
def angularPart (l k : ℕ) : C(Latitude, ℂ) :=
  ⟨fun x => polarMode l k x,
    Complex.continuous_ofReal.comp ((polarMode_continuous l k).comp continuous_subtype_val)⟩
```

### `PhyslibElectromagnetism.Curved.Angular.raw`

The index n starts at the lowest physical degree ℓ = k.

```lean
def PhyslibElectromagnetism.Curved.Angular.raw (k n : ℕ) : ↥PhyslibElectromagnetism.Curved.Angular.Polar
```

Definition:

```lean
def raw (k n : ℕ) : Polar :=
  ContinuousMap.toLp 2 latMeasure ℂ (angularPart (k+n) k)
```

### `PhyslibElectromagnetism.Curved.Angular.raw_ae`

Equality almost everywhere with the explicit functions.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raw_ae (k n : ℕ) :
  ↑↑(PhyslibElectromagnetism.Curved.Angular.raw k
          n) =ᵐ[PhyslibElectromagnetism.Curved.Angular.latMeasure]
    fun x => ↑(PhyslibElectromagnetism.Curved.Angular.polarMode (k + n) k ↑x)
```

### `PhyslibElectromagnetism.Curved.Angular.raw_ne`

Nonzero polar vector at every allowed order and degree.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raw_ne (k n : ℕ) :
  PhyslibElectromagnetism.Curved.Angular.raw k n ≠ 0
```

### `PhyslibElectromagnetism.Curved.Angular.raw_orthogonal`

The weighted Wronskian identity implies orthogonality in this
complex Hilbert space.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raw_orthogonal (k : ℕ) {n m : ℕ} (h : n ≠ m) :
  inner ℂ (PhyslibElectromagnetism.Curved.Angular.raw k n)
      (PhyslibElectromagnetism.Curved.Angular.raw k m) =
    0
```

Hypotheses:

- `h : n ≠ m`

### `PhyslibElectromagnetism.Curved.Angular.unitPolar`

Unit polar eigenfunction with fixed Condon–Shortley phase.

```lean
def PhyslibElectromagnetism.Curved.Angular.unitPolar (k n : ℕ) :
  ↥PhyslibElectromagnetism.Curved.Angular.Polar
```

Definition:

```lean
def unitPolar (k n : ℕ) : Polar := (‖raw k n‖ : ℂ)⁻¹ • raw k n
```

### `PhyslibElectromagnetism.Curved.Angular.unitPolar_orthonormal`

The normalised polar eigenfunctions form an orthonormal system.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.unitPolar_orthonormal (k : ℕ) :
  Orthonormal ℂ (PhyslibElectromagnetism.Curved.Angular.unitPolar k)
```
