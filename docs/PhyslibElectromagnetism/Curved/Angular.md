# Axisymmetric magnetic multipoles

Module `PhyslibElectromagnetism.Curved.Angular`, source [`PhyslibElectromagnetism/Curved/Angular.lean`](../../../PhyslibElectromagnetism/Curved/Angular.lean).

For x = cos θ the axial covector harmonic is Uₗ(x) dφ with
Uₗ(x) = (1−x²) P'ₗ(x). The ordinary (unshifted) Legendre polynomial Pₗ
is normalised by Pₗ(1) = 1. We construct both polynomials together by a
first-order recurrence. This gives the weighted derivative identities
needed for Maxwell's equations without any division at a pole. The
angle θ is in radians. For example, ℓ = 1 gives sin²θ.

### `PhyslibElectromagnetism.Curved.Angular.eigen`

Angular eigenvalue ℓ(ℓ+1).

```lean
def PhyslibElectromagnetism.Curved.Angular.eigen (l : ℕ) : ℝ
```

Definition:

```lean
def eigen (l : ℕ) : ℝ := l * ((l : ℝ) + 1)
```

### `PhyslibElectromagnetism.Curved.Angular.pair`

Simultaneous polynomial recurrence for (Pₗ,Uₗ).

```lean
def PhyslibElectromagnetism.Curved.Angular.pair : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
```

Definition:

```lean
def pair : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => 1, fun _ => 0)
  | l+1 =>
    let z := pair l
    (fun x => x * z.1 x - z.2 x / ((l : ℝ) + 1),
     fun x => ((l : ℝ) + 1) * (1-x^2) * z.1 x + x * z.2 x)
```

### `PhyslibElectromagnetism.Curved.Angular.legendre`

Legendre polynomial Pₗ evaluated at x.

```lean
def PhyslibElectromagnetism.Curved.Angular.legendre (l : ℕ) : ℝ → ℝ
```

Definition:

```lean
def legendre (l : ℕ) := (pair l).1
```

### `PhyslibElectromagnetism.Curved.Angular.axial`

Axial polynomial Uₗ.

```lean
def PhyslibElectromagnetism.Curved.Angular.axial (l : ℕ) : ℝ → ℝ
```

Definition:

```lean
def axial (l : ℕ) := (pair l).2
```

### `PhyslibElectromagnetism.Curved.Angular.smooth`

Both polynomial components are smooth to every finite order.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.smooth (l n : ℕ) :
  ContDiff ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.legendre l) ∧
    ContDiff ℝ (↑n) (PhyslibElectromagnetism.Curved.Angular.axial l)
```

### `PhyslibElectromagnetism.Curved.Angular.system`

Legendre's equation in first-order form, including both endpoints.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.system (l : ℕ) (x : ℝ) :
  (1 - x ^ 2) * deriv (PhyslibElectromagnetism.Curved.Angular.legendre l) x =
      PhyslibElectromagnetism.Curved.Angular.axial l x ∧
    HasDerivAt (PhyslibElectromagnetism.Curved.Angular.axial l)
      (-PhyslibElectromagnetism.Curved.Angular.eigen l *
        PhyslibElectromagnetism.Curved.Angular.legendre l x)
      x
```

### `PhyslibElectromagnetism.Curved.Angular.endpoint`

Normalisation and exact slope at the north pole.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.endpoint (l : ℕ) :
  PhyslibElectromagnetism.Curved.Angular.legendre l 1 = 1 ∧
    PhyslibElectromagnetism.Curved.Angular.axial l 1 = 0 ∧
      2 * deriv (PhyslibElectromagnetism.Curved.Angular.legendre l) 1 =
        PhyslibElectromagnetism.Curved.Angular.eigen l
```

### `PhyslibElectromagnetism.Curved.Angular.profile`

Coefficient of dφ in the angular part of the potential.

```lean
def PhyslibElectromagnetism.Curved.Angular.profile (l : ℕ) (θ : ℝ) : ℝ
```

Definition:

```lean
def profile (l : ℕ) (θ : ℝ) := axial l (Real.cos θ)
```

### `PhyslibElectromagnetism.Curved.Angular.factor`

Angular factor remaining in the time and radial Maxwell fluxes.

```lean
def PhyslibElectromagnetism.Curved.Angular.factor (l : ℕ) (θ : ℝ) : ℝ
```

Definition:

```lean
def factor (l : ℕ) (θ : ℝ) := Real.sin θ * deriv (legendre l) (Real.cos θ)
```

### `PhyslibElectromagnetism.Curved.Angular.polarFlux`

Regular expression for the polar derivative divided by sin θ.

```lean
def PhyslibElectromagnetism.Curved.Angular.polarFlux (l : ℕ) (θ : ℝ) : ℝ
```

Definition:

```lean
def polarFlux (l : ℕ) (θ : ℝ) := eigen l * legendre l (Real.cos θ)
```

### `PhyslibElectromagnetism.Curved.Angular.profile_smooth`

The angular coefficient is smooth in θ.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.profile_smooth (l : ℕ) :
  ContDiff ℝ 2 (PhyslibElectromagnetism.Curved.Angular.profile l)
```

### `PhyslibElectromagnetism.Curved.Angular.profile_eq`

There is no singular quotient in the angular coefficient.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.profile_eq (l : ℕ) (θ : ℝ) :
  PhyslibElectromagnetism.Curved.Angular.profile l θ =
    Real.sin θ * PhyslibElectromagnetism.Curved.Angular.factor l θ
```

### `PhyslibElectromagnetism.Curved.Angular.dipole`

The axial vector harmonic of degree one is the dipole.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.dipole (θ : ℝ) :
  PhyslibElectromagnetism.Curved.Angular.profile 1 θ = Real.sin θ ^ 2
```

### `PhyslibElectromagnetism.Curved.Angular.profile_deriv`

The polar part of dA.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.profile_deriv (l : ℕ) (θ : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Angular.profile l)
    (PhyslibElectromagnetism.Curved.Angular.polarFlux l θ * Real.sin θ) θ
```

### `PhyslibElectromagnetism.Curved.Angular.polarFlux_deriv`

Differentiating the polar flux produces the angular barrier.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polarFlux_deriv (l : ℕ) (θ : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Angular.polarFlux l)
    (-PhyslibElectromagnetism.Curved.Angular.eigen l *
      PhyslibElectromagnetism.Curved.Angular.factor l θ)
    θ
```

### `PhyslibElectromagnetism.Curved.Angular.factor_diff`

The remaining flux factor is differentiable at every latitude.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.factor_diff (l : ℕ) :
  Differentiable ℝ (PhyslibElectromagnetism.Curved.Angular.factor l)
```

### `PhyslibElectromagnetism.Curved.Angular.nonzero`

Every positive degree has a non-node in the regular polar chart.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.nonzero {l : ℕ} (hl : 0 < l) :
  ∃ θ, 0 < θ ∧ θ < Real.pi ∧ 0 < PhyslibElectromagnetism.Curved.Angular.factor l θ
```

Hypotheses:

- `hl : 0 < l`
