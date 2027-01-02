# A Gaussian solution of the paraxial wave equation

Module `PhyslibElectromagnetism.Optics.Gaussian`, source [`PhyslibElectromagnetism/Optics/Gaussian.lean`](../../../PhyslibElectromagnetism/Optics/Gaussian.lean).

Use the carrier exp(i k z − i ω t). The envelope has unit amplitude at the
waist centre, Rayleigh range b > 0 in m and wave number k > 0 in rad/m.
The transverse coordinates x, y and axial displacement z are in metres.
The reciprocal beam parameter used by QMKit and Etalon has negative
imaginary part, so the forward field uses its complex conjugate.

### `PhyslibElectromagnetism.Paraxial.width`

Complex width, with real part b and imaginary part z, in metres.

```lean
def PhyslibElectromagnetism.Paraxial.width (b z : ℝ) : ℂ
```

Definition:

```lean
def width (b z : ℝ) : ℂ := b + I * z
```

### `PhyslibElectromagnetism.Paraxial.gaussian`

Fundamental circular Gaussian envelope with a flat phase at z = 0.

```lean
def PhyslibElectromagnetism.Paraxial.gaussian (b k x y z : ℝ) : ℂ
```

Definition:

```lean
def gaussian (b k x y z : ℝ) : ℂ :=
  b / width b z * exp (-↑k * (↑x ^ 2 + ↑y ^ 2) / (2 * width b z))
```

### `PhyslibElectromagnetism.Paraxial.gaussian_pde`

The Gaussian solves Δ⊥u + 2ik ∂z u = 0 everywhere, including the waist.
All derivatives are with respect to real spatial coordinates.

```lean
theorem PhyslibElectromagnetism.Paraxial.gaussian_pde {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
  deriv (fun t => deriv (fun u => PhyslibElectromagnetism.Paraxial.gaussian b k u y z) t) x +
        deriv (fun t => deriv (fun u => PhyslibElectromagnetism.Paraxial.gaussian b k x u z) t) y +
      2 * Complex.I * ↑k * deriv (PhyslibElectromagnetism.Paraxial.gaussian b k x y) z =
    0
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibElectromagnetism.Paraxial.gaussian_intensity`

Physical intensity. The 1/e² radius squared is 2(b²+z²)/(kb), twice
the waist value after one Rayleigh range.

```lean
theorem PhyslibElectromagnetism.Paraxial.gaussian_intensity {b : ℝ} (hb : 0 < b) (k x y z : ℝ) :
  ‖PhyslibElectromagnetism.Paraxial.gaussian b k x y z‖ ^ 2 =
    b ^ 2 / (b ^ 2 + z ^ 2) * Real.exp (-k * b * (x ^ 2 + y ^ 2) / (b ^ 2 + z ^ 2))
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibElectromagnetism.Paraxial.curvature`

The reciprocal q of the Gaussian in the Etalon convention.

```lean
def PhyslibElectromagnetism.Paraxial.curvature (b z : ℝ) : ℂ
```

Definition:

```lean
def curvature (b z : ℝ) : ℂ := conj (I / width b z)
```

### `PhyslibElectromagnetism.Paraxial.gaussian_curvature`

Express the transverse phase and attenuation in terms of the same
reciprocal parameter that the cavity round trip acts on.

```lean
theorem PhyslibElectromagnetism.Paraxial.gaussian_curvature (b k x y z : ℝ) :
  PhyslibElectromagnetism.Paraxial.gaussian b k x y z =
    ↑b / PhyslibElectromagnetism.Paraxial.width b z *
      Complex.exp
        (Complex.I * ↑k * (starRingEnd ℂ) (PhyslibElectromagnetism.Paraxial.curvature b z) *
            (↑x ^ 2 + ↑y ^ 2) /
          2)
```

### `PhyslibElectromagnetism.Paraxial.free_curvature`

Translation by L metres is exactly the free-space ABCD map on 1/q.

```lean
theorem PhyslibElectromagnetism.Paraxial.free_curvature {b : ℝ} (hb : 0 < b) (L z : ℝ) :
  have M := PhyslibElectromagnetism.Etalon.free L;
  have q := PhyslibElectromagnetism.Paraxial.curvature b z;
  (↑(M 1 0) + ↑(M 1 1) * q) / (↑(M 0 0) + ↑(M 0 1) * q) =
    PhyslibElectromagnetism.Paraxial.curvature b (z + L)
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibElectromagnetism.Paraxial.envelope_residual`

The exact scalar Helmholtz residual after removing a forward carrier.
Along one axial line U is the envelope and W its transverse Laplacian
at the evaluation point. Factoring out the carrier leaves exactly one
term beyond the paraxial equation, the second axial derivative.

```lean
theorem PhyslibElectromagnetism.Paraxial.envelope_residual (U : ℝ → ℂ) (k z : ℝ) (W : ℂ)
  (du : Differentiable ℝ U) (ddu : DifferentiableAt ℝ (deriv U) z) :
  have c := fun s => Complex.exp (Complex.I * ↑(s * k));
  deriv (deriv fun s => c s * U s) z + c z * W + ↑k ^ 2 * (c z * U z) =
    c z * (W + 2 * Complex.I * ↑k * deriv U z + deriv (deriv U) z)
```

Hypotheses:

- `du : Differentiable ℝ U`
- `ddu : DifferentiableAt ℝ (deriv U) z`

### `PhyslibElectromagnetism.Paraxial.paraxial_transfer`

For transverse Laplacian eigenvalue −p, the paraxial envelope
equation uniquely gives the multiplier used by `propagation_error` after
restoring the carrier. L is in metres and k > 0 in rad/m.

```lean
theorem PhyslibElectromagnetism.Paraxial.paraxial_transfer {k L p : ℝ} (hk : 0 < k) (hl : 0 ≤ L) (U : ℝ → ℂ)
  (du : ∀ z ∈ Set.Icc 0 L, DifferentiableAt ℝ U z)
  (pde : ∀ z ∈ Set.Icc 0 L, -↑p * U z + 2 * Complex.I * ↑k * deriv U z = 0) :
  Complex.exp (Complex.I * ↑(L * k)) * U L =
    Complex.exp (Complex.I * ↑(L * (k - p / (2 * k)))) * U 0
```

Hypotheses:

- `hk : 0 < k`
- `hl : 0 ≤ L`
- `du : ∀ z ∈ Set.Icc 0 L, DifferentiableAt ℝ U z`
- `pde : ∀ z ∈ Set.Icc 0 L, -↑p * U z + 2 * Complex.I * ↑k * deriv U z = 0`
