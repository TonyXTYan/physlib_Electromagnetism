# Polar orthogonality at every azimuthal order

Module `PhyslibElectromagnetism.Curved.LegendreOrthogonal`, source [`PhyslibElectromagnetism/Curved/LegendreOrthogonal.lean`](../../../PhyslibElectromagnetism/Curved/LegendreOrthogonal.lean).

Differentiate Legendre's equation k times before introducing the
weight. This keeps both endpoints regular. The Wronskian of any
two degrees vanishes at both poles, yielding orthogonality for the
physical area measure dx, where x = cos θ.

### `PhyslibElectromagnetism.Curved.Angular.D_equation`

Differentiating Legendre's equation k times gives the differential
equation for the polynomial after removal of the polar weight.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_equation (l k : ℕ) (x : ℝ) :
  (1 - x ^ 2) * PhyslibElectromagnetism.Curved.Angular.D l (k + 2) x -
        2 * (↑k + 1) * x * PhyslibElectromagnetism.Curved.Angular.D l (k + 1) x +
      (PhyslibElectromagnetism.Curved.Angular.eigen l -
          PhyslibElectromagnetism.Curved.Angular.eigen k) *
        PhyslibElectromagnetism.Curved.Angular.D l k x =
    0
```

### `PhyslibElectromagnetism.Curved.Angular.weighted_derivative`

The weighted Sturm–Liouville identity holds even at ±1.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.weighted_derivative (l k : ℕ) (x : ℝ) :
  HasDerivAt (fun y => (1 - y ^ 2) ^ (k + 1) * PhyslibElectromagnetism.Curved.Angular.D l (k + 1) y)
    ((PhyslibElectromagnetism.Curved.Angular.eigen k -
          PhyslibElectromagnetism.Curved.Angular.eigen l) *
        (1 - x ^ 2) ^ k *
      PhyslibElectromagnetism.Curved.Angular.D l k x)
    x
```

### `PhyslibElectromagnetism.Curved.Angular.D_orthogonal`

Orthogonality of the polynomial factors with their correct
order-dependent measure.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_orthogonal (k : ℕ) {l m : ℕ} (hlm : l ≠ m) :
  ∫ (x : ℝ) in Set.Icc (-1) 1,
      (1 - x ^ 2) ^ k * PhyslibElectromagnetism.Curved.Angular.D l k x *
        PhyslibElectromagnetism.Curved.Angular.D m k x =
    0
```

Hypotheses:

- `hlm : l ≠ m`

### `PhyslibElectromagnetism.Curved.Angular.polarMode`

Continuous representative of the associated Legendre function
on the closed polar interval.

```lean
def PhyslibElectromagnetism.Curved.Angular.polarMode (l k : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
def polarMode (l k : ℕ) (x : ℝ) : ℝ := (-Real.sqrt (1-x^2))^k * D l k x
```

### `PhyslibElectromagnetism.Curved.Angular.polarMode_continuous`

Smoothness in the polar angle is consistent with a continuous
function of cos θ at both poles.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polarMode_continuous (l k : ℕ) :
  Continuous (PhyslibElectromagnetism.Curved.Angular.polarMode l k)
```

### `PhyslibElectromagnetism.Curved.Angular.polarMode_cos`

Identification with the Maxwell modes on the original chart.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polarMode_cos (l k : ℕ) {θ : ℝ} (hs : 0 < Real.sin θ) :
  PhyslibElectromagnetism.Curved.Angular.polarMode l k (Real.cos θ) =
    PhyslibElectromagnetism.Curved.Angular.P l k θ
```

Hypotheses:

- `hs : 0 < Real.sin θ`

### `PhyslibElectromagnetism.Curved.Angular.polarMode_orthogonal`

Orthogonality for the physical measure, with no extra weight.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polarMode_orthogonal (k : ℕ) {l m : ℕ} (hlm : l ≠ m) :
  ∫ (x : ℝ) in Set.Icc (-1) 1,
      PhyslibElectromagnetism.Curved.Angular.polarMode l k x *
        PhyslibElectromagnetism.Curved.Angular.polarMode m k x =
    0
```

Hypotheses:

- `hlm : l ≠ m`
