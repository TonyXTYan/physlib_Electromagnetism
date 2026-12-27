# Work and stability for an adjoint pair of staggered curl updates

Module `PhyslibElectromagnetism.Volume.Yee`, source [`PhyslibElectromagnetism/Volume/Yee.lean`](../../../PhyslibElectromagnetism/Volume/Yee.lean).

In the right-handed Maxwell convention the magnetic update subtracts
the forward electric curl. The electric update adds its adjoint. Real
inner products may include both quadratures of exp(+iωt) with opposite
Bloch phases at paired faces. Use mass-scaled fields with relative
permittivity and permeability absorbed in their square roots. In SI,
E and Z₀H are in V/m and the energy unit is ε₀ times cell volume / 2.

The dimensionless map A includes the time step. The X state at integer
times may also include electric polarisation and magnetic current, the
Y state at half times magnetic polarisation and electric current.
Sources, absorbing layers and damping enter as increments f and g.
Zero maps and a real scalar pair of matched couplings satisfy the
adjoint hypothesis. The discrete curl and any boundary closure used in
an application must satisfy this hypothesis separately.

### `PhyslibElectromagnetism.Yee.energy`

Modified energy at a staggered pair of times. The mixed term matters
even for a plane wave in vacuum.

```lean
def PhyslibElectromagnetism.Yee.energy.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : X → Y) (x : X) (y : Y) : ℝ
```

Definition:

```lean
def energy (A : X → Y) (x : X) (y : Y) : ℝ :=
  ‖x‖^2 + ‖y‖^2 - ⟪A x, y⟫_ℝ
```

### `PhyslibElectromagnetism.Yee.work`

Exact discrete work theorem for a magnetic half step followed by an
electric half step, with arbitrary external or dissipative increments.

```lean
theorem PhyslibElectromagnetism.Yee.work.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : X → Y) (B : Y → X)
  (adj : ∀ (x : X) (y : Y), inner ℝ (A x) y = inner ℝ x (B y)) (x x' f : X) (y y' g : Y)
  (faraday : y' - y = g - A x) (ampere : x' - x = f + B y') :
  PhyslibElectromagnetism.Yee.energy A x' y' - PhyslibElectromagnetism.Yee.energy A x y =
    inner ℝ (x' + x) f + inner ℝ (y' + y) g
```

Hypotheses:

- `adj : ∀ (x : X) (y : Y), inner ℝ (A x) y = inner ℝ x (B y)`
- `faraday : y' - y = g - A x`
- `ampere : x' - x = f + B y'`

### `PhyslibElectromagnetism.Yee.passive`

Passive increments do not increase modified energy. The zero-work
case includes lossless closed cavities and periodic supercells.

```lean
theorem PhyslibElectromagnetism.Yee.passive.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : X → Y) (B : Y → X)
  (adj : ∀ (x : X) (y : Y), inner ℝ (A x) y = inner ℝ x (B y)) (x x' f : X) (y y' g : Y)
  (faraday : y' - y = g - A x) (ampere : x' - x = f + B y') (hx : inner ℝ (x' + x) f ≤ 0)
  (hy : inner ℝ (y' + y) g ≤ 0) :
  PhyslibElectromagnetism.Yee.energy A x' y' ≤ PhyslibElectromagnetism.Yee.energy A x y
```

Hypotheses:

- `adj : ∀ (x : X) (y : Y), inner ℝ (A x) y = inner ℝ x (B y)`
- `faraday : y' - y = g - A x`
- `ampere : x' - x = f + B y'`
- `hx : inner ℝ (x' + x) f ≤ 0`
- `hy : inner ℝ (y' + y) g ≤ 0`

### `PhyslibElectromagnetism.Yee.coercive`

A uniform bound on the scaled coupling gives a quantitative lower
bound on energy. For s below two this controls both state norms.

```lean
theorem PhyslibElectromagnetism.Yee.coercive.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : X → Y) (s : ℝ) (hs : 0 ≤ s)
  (bound : ∀ (x : X), ‖A x‖ ≤ s * ‖x‖) (x : X) (y : Y) :
  (1 - s / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ PhyslibElectromagnetism.Yee.energy A x y
```

Hypotheses:

- `hs : 0 ≤ s`
- `bound : ∀ (x : X), ‖A x‖ ≤ s * ‖x‖`

### `PhyslibElectromagnetism.Yee.positive`

With strict CFL margin the modified energy is positive for every
nonzero pair in the mass-scaled state.

```lean
theorem PhyslibElectromagnetism.Yee.positive.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : X → Y) (s : ℝ) (hs : 0 ≤ s) (hc : s < 2)
  (bound : ∀ (x : X), ‖A x‖ ≤ s * ‖x‖) (x : X) (y : Y) (hne : x ≠ 0 ∨ y ≠ 0) :
  0 < PhyslibElectromagnetism.Yee.energy A x y
```

Hypotheses:

- `hs : 0 ≤ s`
- `hc : s < 2`
- `bound : ∀ (x : X), ‖A x‖ ≤ s * ‖x‖`
- `hne : x ≠ 0 ∨ y ≠ 0`

### `PhyslibElectromagnetism.Yee.curl_symbol`

Three-dimensional transverse symbol. Its squared gain is the
difference-vector norm squared times the field norm squared, reduced
by the longitudinal projection.

```lean
theorem PhyslibElectromagnetism.Yee.curl_symbol (a b c x y z : ℝ) :
  (b * z - c * y) ^ 2 + (c * x - a * z) ^ 2 + (a * y - b * x) ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (a * x + b * y + c * z) ^ 2
```

### `PhyslibElectromagnetism.Yee.symbol_bound`

The three discrete wave numbers 2 sin(kᵢ Δx/2) give a sharp squared
curl bound of twelve before restoring the grid pitch.

```lean
theorem PhyslibElectromagnetism.Yee.symbol_bound (a b c x y z : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
  (hc : |c| ≤ 2) :
  (b * z - c * y) ^ 2 + (c * x - a * z) ^ 2 + (a * y - b * x) ^ 2 ≤ 12 * (x ^ 2 + y ^ 2 + z ^ 2)
```

Hypotheses:

- `ha : |a| ≤ 2`
- `hb : |b| ≤ 2`
- `hc : |c| ≤ 2`

### `PhyslibElectromagnetism.Yee.bloch_norm`

A forward Bloch seam multiplies a quadrature pair by exp(−iφ).
It is an isometry, so the opposite phase is its inverse and adjoint.

```lean
theorem PhyslibElectromagnetism.Yee.bloch_norm (φ x y : ℝ) :
  (Real.cos φ * x + Real.sin φ * y) ^ 2 + (Real.cos φ * y - Real.sin φ * x) ^ 2 = x ^ 2 + y ^ 2
```
