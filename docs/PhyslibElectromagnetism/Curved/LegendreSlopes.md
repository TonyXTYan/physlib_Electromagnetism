# Polynomial factors of the associated Legendre modes

Module `PhyslibElectromagnetism.Curved.LegendreSlopes`, source [`PhyslibElectromagnetism/Curved/LegendreSlopes.lean`](../../../PhyslibElectromagnetism/Curved/LegendreSlopes.lean).

Extend the two slope identities of QMKitChecks.Quadrature.leg_slopes
to all orders using the simultaneous recurrence in Angular. With
x = cos θ, the factor remaining in Pₗᵏ after dividing out (−sin θ)ᵏ
is the kth derivative of the ordinary Legendre polynomial. These
derivatives extend across both endpoints.

### `PhyslibElectromagnetism.Curved.Angular.D`

The kth polynomial derivative of Pₗ.

```lean
def PhyslibElectromagnetism.Curved.Angular.D (l : ℕ) : ℕ → ℝ → ℝ
```

Definition:

```lean
def D (l : ℕ) : ℕ → ℝ → ℝ
  | 0 => legendre l
  | k+1 => deriv (D l k)
```

### `PhyslibElectromagnetism.Curved.Angular.D_smooth`

Smoothness on the full real line, at every finite order.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_smooth (l k n : ℕ) :
  ContDiff ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.D l k)
```

### `PhyslibElectromagnetism.Curved.Angular.D_deriv`

Each polynomial has the next one as its derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_deriv (l k : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Angular.D l k)
    (PhyslibElectromagnetism.Curved.Angular.D l (k + 1) x) x
```

### `PhyslibElectromagnetism.Curved.Angular.D_slopes`

The slope identities for arbitrary angular order.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_slopes (l k : ℕ) (x : ℝ) :
  PhyslibElectromagnetism.Curved.Angular.D (l + 1) (k + 1) x =
      (↑l + 1 + ↑k) * PhyslibElectromagnetism.Curved.Angular.D l k x +
        x * PhyslibElectromagnetism.Curved.Angular.D l (k + 1) x ∧
    x * PhyslibElectromagnetism.Curved.Angular.D (l + 1) (k + 1) x -
        PhyslibElectromagnetism.Curved.Angular.D l (k + 1) x =
      (↑l + 1 - ↑k) * PhyslibElectromagnetism.Curved.Angular.D (l + 1) k x
```

### `PhyslibElectromagnetism.Curved.Angular.diagonal`

At the least degree for a fixed order the polynomial factor
is a strictly positive constant.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.diagonal (k : ℕ) :
  ∃ c, 0 < c ∧ PhyslibElectromagnetism.Curved.Angular.D k k = fun x => c
```

### `PhyslibElectromagnetism.Curved.Angular.D_up`

Raising degree by one at fixed order.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_up (l k : ℕ) (x : ℝ) :
  (↑l + 1 - ↑k) * PhyslibElectromagnetism.Curved.Angular.D (l + 1) k x =
    (↑l + 1 + ↑k) * x * PhyslibElectromagnetism.Curved.Angular.D l k x -
      (1 - x ^ 2) * PhyslibElectromagnetism.Curved.Angular.D l (k + 1) x
```

### `PhyslibElectromagnetism.Curved.Angular.D_bonnet`

Multiplication by the polar coordinate in the interior of the
degree recurrence.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.D_bonnet (l k : ℕ) (x : ℝ) :
  (2 * ↑l + 3) * x * PhyslibElectromagnetism.Curved.Angular.D (l + 1) k x =
    (↑l + 2 - ↑k) * PhyslibElectromagnetism.Curved.Angular.D (l + 2) k x +
      (↑l + 1 + ↑k) * PhyslibElectromagnetism.Curved.Angular.D l k x
```

### `PhyslibElectromagnetism.Curved.Angular.P_eq_D`

Bridge to the associated Legendre factor of the actual Maxwell
potential on its regular angular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.P_eq_D (l k : ℕ) {θ : ℝ} (hs : Real.sin θ ≠ 0) :
  PhyslibElectromagnetism.Curved.Angular.P l k θ =
    (-Real.sin θ) ^ k * PhyslibElectromagnetism.Curved.Angular.D l k (Real.cos θ)
```

Hypotheses:

- `hs : Real.sin θ ≠ 0`
