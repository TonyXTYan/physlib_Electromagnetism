# Finite-time convergence of the staggered vacuum Yee scheme

Module `PhyslibElectromagnetism.Models.Convergence`, source [`PhyslibElectromagnetism/Models/Convergence.lean`](../../../PhyslibElectromagnetism/Models/Convergence.lean).

Take Eₓ = sin(kz) cos(ckt), Z₀Hᵧ = -cos(kz) sin(ckt) in V/m.
The ends are perfect conductors at nodes where sin(kz) vanishes.
With u = k Δz / 2 and S = c Δt / Δz, the edge and node differences
preserve this spatial mode. We compare amplitudes at integer electric
and half-integer magnetic times. All arithmetic is exact.

### `PhyslibElectromagnetism.Cavity.differences`

The two centred spatial differences used at an edge and a node,
respectively. The common factor in the amplitude updates is 2 S sin u.

```lean
theorem PhyslibElectromagnetism.Cavity.differences (z u : ℝ) :
  Real.sin (z - u) - Real.sin (z + u) = -2 * Real.sin u * Real.cos z ∧
    Real.cos (z - u) - Real.cos (z + u) = 2 * Real.sin u * Real.sin z
```

### `PhyslibElectromagnetism.Cavity.stencil`

A modal step solves the physical Yee stencils at every edge and
interior node. Here z is the centre phase kz for the stencil in question.
At a wall with sin z = 0 the electric sample stays zero.

```lean
theorem PhyslibElectromagnetism.Cavity.stencil (z S u E H E' H' : ℝ)
  (faraday : H' - H = -(2 * S * Real.sin u) * E) (ampere : E' - E = 2 * S * Real.sin u * H') :
  H' * Real.cos z = H * Real.cos z + S * (E * Real.sin (z - u) - E * Real.sin (z + u)) ∧
    E' * Real.sin z = E * Real.sin z + S * (H' * Real.cos (z - u) - H' * Real.cos (z + u))
```

Hypotheses:

- `faraday : H' - H = -(2 * S * Real.sin u) * E`
- `ampere : E' - E = 2 * S * Real.sin u * H'`

### `PhyslibElectromagnetism.Cavity.Q`

Modified energy for a single mode with dimensionless coupling a.

```lean
def PhyslibElectromagnetism.Cavity.Q (a x y : ℝ) : ℝ
```

Definition:

```lean
def Q (a x y : ℝ) := x^2+y^2-a*x*y
```

### `PhyslibElectromagnetism.Cavity.step`

Work of two additive defects costs at most twice the larger defect
in square-root energy, uniformly for |a| ≤ 1. Zero defects conserve Q.

```lean
theorem PhyslibElectromagnetism.Cavity.step (a x y X Y f g d : ℝ) (ha : |a| ≤ 1) (hf : |f| ≤ d)
  (hg : |g| ≤ d) (hy : Y - y = g - a * x) (hx : X - x = f + a * Y) :
  √(PhyslibElectromagnetism.Cavity.Q a X Y) ≤ √(PhyslibElectromagnetism.Cavity.Q a x y) + 2 * d
```

Hypotheses:

- `ha : |a| ≤ 1`
- `hf : |f| ≤ d`
- `hg : |g| ≤ d`
- `hy : Y - y = g - a * x`
- `hx : X - x = f + a * Y`

### `PhyslibElectromagnetism.Cavity.consistency`

Cubic consistency from the sine remainder, for 0 ≤ u ≤ 1/2 and
0 ≤ S ≤ 1. This range keeps the modal coupling within the energy bound.

```lean
theorem PhyslibElectromagnetism.Cavity.consistency (S u : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1) (hu : 0 ≤ u)
  (hu' : u ≤ 1 / 2) : |2 * S * Real.sin u| ≤ 1 ∧ |2 * S * Real.sin u - 2 * Real.sin (S * u)| ≤ u ^ 3
```

Hypotheses:

- `hs : 0 ≤ S`
- `hs' : S ≤ 1`
- `hu : 0 ≤ u`
- `hu' : u ≤ 1 / 2`

### `PhyslibElectromagnetism.Cavity.global_error`

Global error after n steps, with the exact half-time initial magnetic
field. E and H are the coefficients of sin(kz) and cos(kz) respectively,
H impedance-scaled. The bound is uniform in the Courant number in [0,1].
For example S = 1/2 and u = π/(2N) with N ≥ 4 describe the fundamental
of an N-interval cavity.

```lean
theorem PhyslibElectromagnetism.Cavity.global_error (S u : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1) (hu : 0 ≤ u)
  (hu' : u ≤ 1 / 2) (E H : ℕ → ℝ) (e₀ : E 0 = 1) (h₀ : H 0 = Real.sin (S * u))
  (faraday : ∀ (j : ℕ), H (j + 1) - H j = -(2 * S * Real.sin u) * E j)
  (ampere : ∀ (j : ℕ), E (j + 1) - E j = 2 * S * Real.sin u * H (j + 1)) (n : ℕ) :
  |E n - Real.cos (↑n * (2 * (S * u)))| + |H n + Real.sin (↑n * (2 * (S * u)) - S * u)| ≤
    4 * ↑n * u ^ 3
```

Hypotheses:

- `hs : 0 ≤ S`
- `hs' : S ≤ 1`
- `hu : 0 ≤ u`
- `hu' : u ≤ 1 / 2`
- `e₀ : E 0 = 1`
- `h₀ : H 0 = Real.sin (S * u)`
- `faraday : ∀ (j : ℕ), H (j + 1) - H j = -(2 * S * Real.sin u) * E j`
- `ampere : ∀ (j : ℕ), E (j + 1) - E j = 2 * S * Real.sin u * H (j + 1)`

### `PhyslibElectromagnetism.Cavity.second_order`

Second-order convergence on any fixed time horizon n u ≤ T.
At fixed positive Courant number and wave number this gives an explicit
mesh-independent constant times Δz², simultaneously for both fields.

```lean
theorem PhyslibElectromagnetism.Cavity.second_order (S u T : ℝ) (hs : 0 ≤ S) (hs' : S ≤ 1) (hu : 0 ≤ u)
  (hu' : u ≤ 1 / 2) (E H : ℕ → ℝ) (e₀ : E 0 = 1) (h₀ : H 0 = Real.sin (S * u))
  (faraday : ∀ (j : ℕ), H (j + 1) - H j = -(2 * S * Real.sin u) * E j)
  (ampere : ∀ (j : ℕ), E (j + 1) - E j = 2 * S * Real.sin u * H (j + 1)) (n : ℕ)
  (time : ↑n * u ≤ T) :
  |E n - Real.cos (↑n * (2 * (S * u)))| + |H n + Real.sin (↑n * (2 * (S * u)) - S * u)| ≤
    4 * T * u ^ 2
```

Hypotheses:

- `hs : 0 ≤ S`
- `hs' : S ≤ 1`
- `hu : 0 ≤ u`
- `hu' : u ≤ 1 / 2`
- `e₀ : E 0 = 1`
- `h₀ : H 0 = Real.sin (S * u)`
- `faraday : ∀ (j : ℕ), H (j + 1) - H j = -(2 * S * Real.sin u) * E j`
- `ampere : ∀ (j : ℕ), E (j + 1) - E j = 2 * S * Real.sin u * H (j + 1)`
- `time : ↑n * u ≤ T`
