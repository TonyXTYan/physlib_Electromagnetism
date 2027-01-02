# The Copson electrostatic kernel in Schwarzschild spacetime

Module `PhyslibElectromagnetism.Curved.Copson`, source [`PhyslibElectromagnetism/Curved/Copson.lean`](../../../PhyslibElectromagnetism/Curved/Copson.lean).

Use G = c = 1, Gaussian charge q, mass M, source radius b and z = cos θ.
The static charge lies on the polar axis. The spherical metric and
Coulomb sector are already available. The missing ingredient for an
off-centre source is the two-variable kernel below. We leave the
homogeneous monopole c free until imposing the Gauss flux condition.

The scalar potential is positive for a positive source with c = M.
The covector potential has the opposite sign, Aₜ = −Φ. We compute
both partial derivatives and verify the exact radial-angular balance
before lifting it to all four Maxwell equations.

### `PhyslibElectromagnetism.Curved.Copson.square`

Squared separation in the static Green function.

```lean
def PhyslibElectromagnetism.Curved.Copson.square (M b r z : ℝ) : ℝ
```

Definition:

```lean
def square (M b r z : ℝ) :=
  (r-M)^2 + (b-M)^2 - 2*(r-M)*(b-M)*z - M^2*(1-z^2)
```

### `PhyslibElectromagnetism.Curved.Copson.D`

Positive square root of the separation polynomial.

```lean
def PhyslibElectromagnetism.Curved.Copson.D (M b r z : ℝ) : ℝ
```

Definition:

```lean
def D (M b r z : ℝ) := Real.sqrt (square M b r z)
```

### `PhyslibElectromagnetism.Curved.Copson.N`

Numerator of the Copson kernel.

```lean
def PhyslibElectromagnetism.Curved.Copson.N (M b r z : ℝ) : ℝ
```

Definition:

```lean
def N (M b r z : ℝ) := (r-M)*(b-M) - M^2*z
```

### `PhyslibElectromagnetism.Curved.Copson.kernel`

The dimensionful Copson kernel, without the monopole correction.

```lean
def PhyslibElectromagnetism.Curved.Copson.kernel (M b r z : ℝ) : ℝ
```

Definition:

```lean
def kernel (M b r z : ℝ) := N M b r z / D M b r z
```

### `PhyslibElectromagnetism.Curved.Copson.scalar`

Static potential with an arbitrary homogeneous Coulomb correction c.

```lean
def PhyslibElectromagnetism.Curved.Copson.scalar (M b q c r z : ℝ) : ℝ
```

Definition:

```lean
def scalar (M b q c r z : ℝ) := q/b * ((kernel M b r z + c) / r)
```

### `PhyslibElectromagnetism.Curved.Copson.radial`

Outward radial electric field times r². The azimuthally averaged
flux through a sphere is half the integral of this function in z.

```lean
def PhyslibElectromagnetism.Curved.Copson.radial (M b q c r z : ℝ) : ℝ
```

Definition:

```lean
def radial (M b q c r z : ℝ) :=
  q/b * (kernel M b r z + c - r * (b*(b-2*M)*((b-M)-(r-M)*z) / D M b r z ^ 3))
```

### `PhyslibElectromagnetism.Curved.Copson.meridional`

Meridional flux density with the sign of minus √(−g) Fᶿᵗ.

```lean
def PhyslibElectromagnetism.Curved.Copson.meridional (M b q r z : ℝ) : ℝ
```

Definition:

```lean
def meridional (M b q r z : ℝ) :=
  q/b * (r * (b*(b-2*M)) * ((1-z^2) / D M b r z ^ 3))
```

### `PhyslibElectromagnetism.Curved.Copson.positive`

Separation vanishes in the physical exterior only at the source.
This also covers the axis on any sphere of radius different from b.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.positive {M b r z : ℝ} (hm : 0 < M) (hb : 2 * M < b)
  (hr : 2 * M < r) (hz : z ≤ 1) (hs : r ≠ b ∨ z < 1) :
  0 < PhyslibElectromagnetism.Curved.Copson.square M b r z
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < r`
- `hz : z ≤ 1`
- `hs : r ≠ b ∨ z < 1`

### `PhyslibElectromagnetism.Curved.Copson.D_ne`

The denominator is nonzero wherever the separation polynomial is positive.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.D_ne {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  PhyslibElectromagnetism.Curved.Copson.D M b r z ≠ 0
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.D_sq`

Algebraic reduction for the denominator on the regular set.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.D_sq {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 2 =
    PhyslibElectromagnetism.Curved.Copson.square M b r z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.D_r`

Radial derivative of the square-root denominator.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.D_r {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (fun t => PhyslibElectromagnetism.Curved.Copson.D M b t z)
    ((r - M - (b - M) * z) / PhyslibElectromagnetism.Curved.Copson.D M b r z) r
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.D_z`

Angular derivative of the denominator in z = cos θ.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.D_z {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.D M b r)
    (-PhyslibElectromagnetism.Curved.Copson.kernel M b r z) z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.kernel_r`

Radial derivative of the Copson kernel.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.kernel_r {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (fun t => PhyslibElectromagnetism.Curved.Copson.kernel M b t z)
    (b * (b - 2 * M) * (b - M - (r - M) * z) / PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 3)
    r
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.kernel_z`

Angular derivative of the Copson kernel.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.kernel_z {M b r z : ℝ}
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.kernel M b r)
    (r * (r - 2 * M) * (b * (b - 2 * M)) / PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 3) z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.scalar_r`

Outward electric field obtained by differentiating the potential.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.scalar_r {M b r z : ℝ} (q c : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) (hr : r ≠ 0) :
  HasDerivAt (fun t => PhyslibElectromagnetism.Curved.Copson.scalar M b q c t z)
    (-(PhyslibElectromagnetism.Curved.Copson.radial M b q c r z / r ^ 2)) r
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`
- `hr : r ≠ 0`

### `PhyslibElectromagnetism.Curved.Copson.scalar_z`

Angular derivative of the corrected potential is independent of c.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.scalar_z {M b r z : ℝ} (q c : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) (hr : r ≠ 0) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.scalar M b q c r)
    (q / b *
      ((r - 2 * M) * (b * (b - 2 * M)) / PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 3))
    z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`
- `hr : r ≠ 0`

### `PhyslibElectromagnetism.Curved.Copson.radial_r`

Partial derivative of the radial flux component.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.radial_r {M b r z : ℝ} (q c : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (fun t => PhyslibElectromagnetism.Curved.Copson.radial M b q c t z)
    (q / b *
      (r * (b * (b - 2 * M)) *
        ((z * PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 2 +
            3 * (b - M - (r - M) * z) * (r - M - (b - M) * z)) /
          PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 5)))
    r
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.meridional_z`

Angular derivative of the meridional flux density.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.meridional_z {M b r z : ℝ} (q : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.meridional M b q r)
    (q / b *
      (r * (b * (b - 2 * M)) *
        ((-2 * z * PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 2 +
            3 * PhyslibElectromagnetism.Curved.Copson.N M b r z * (1 - z ^ 2)) /
          PhyslibElectromagnetism.Curved.Copson.D M b r z ^ 5)))
    z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`

### `PhyslibElectromagnetism.Curved.Copson.balance`

The vacuum Gauss equation. The radial and meridional terms cancel
after changing angular variables from θ to z = cos θ.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.balance {M b r z : ℝ} (q c : ℝ)
  (h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z) :
  deriv (fun t => PhyslibElectromagnetism.Curved.Copson.radial M b q c t z) r =
    deriv (PhyslibElectromagnetism.Curved.Copson.meridional M b q r) z
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Curved.Copson.square M b r z`
