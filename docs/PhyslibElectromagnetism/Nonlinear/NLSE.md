# A fundamental bright soliton

Module `PhyslibElectromagnetism.Nonlinear.NLSE`, source [`PhyslibElectromagnetism/Nonlinear/NLSE.lean`](../../../PhyslibElectromagnetism/Nonlinear/NLSE.lean).

Use the forward optical carrier exp(i(kz − ωt)), retarded time in units
of a positive width T and distance in dispersion lengths T²/|β₂|. Scale
the squared envelope magnitude by |β₂|/(γ T²). Here β₂ < 0 and γ > 0.
With only quadratic dispersion and instantaneous Kerr response the
lossless equation becomes ∂z A = i ∂tt A / 2 + i |A|² A.

The result holds on the whole real time axis. Periodic time windows
and higher-order perturbations require separate treatment.

### `PhyslibElectromagnetism.NLSE.pulse`

Unit peak amplitude, with squared amplitude equal to normalised power.

```lean
def PhyslibElectromagnetism.NLSE.pulse (t : ℝ) : ℝ
```

Definition:

```lean
def pulse (t : ℝ) : ℝ := 1 / cosh t
```

### `PhyslibElectromagnetism.NLSE.curvature`

The sech profile balances the cubic term against its curvature.

```lean
theorem PhyslibElectromagnetism.NLSE.curvature (t : ℝ) :
  HasDerivAt (deriv PhyslibElectromagnetism.NLSE.pulse)
    (PhyslibElectromagnetism.NLSE.pulse t - 2 * PhyslibElectromagnetism.NLSE.pulse t ^ 3) t
```

### `PhyslibElectromagnetism.NLSE.x`

Real quadrature of the soliton.

```lean
def PhyslibElectromagnetism.NLSE.x (z t : ℝ) : ℝ
```

Definition:

```lean
def x (z t : ℝ) : ℝ := cos (z / 2) * pulse t
```

### `PhyslibElectromagnetism.NLSE.y`

Imaginary quadrature of the soliton.

```lean
def PhyslibElectromagnetism.NLSE.y (z t : ℝ) : ℝ
```

Definition:

```lean
def y (z t : ℝ) : ℝ := sin (z / 2) * pulse t
```

### `PhyslibElectromagnetism.NLSE.power`

The power profile is translation-invariant in the propagation coordinate.

```lean
theorem PhyslibElectromagnetism.NLSE.power (z t : ℝ) :
  PhyslibElectromagnetism.NLSE.x z t ^ 2 + PhyslibElectromagnetism.NLSE.y z t ^ 2 =
    PhyslibElectromagnetism.NLSE.pulse t ^ 2
```

### `PhyslibElectromagnetism.NLSE.fundamental_soliton`

Both quadratures of sech(t) exp(iz/2) satisfy the focusing nonlinear
Schrödinger equation. The two inner derivatives are in retarded time.

```lean
theorem PhyslibElectromagnetism.NLSE.fundamental_soliton (z t : ℝ) :
  HasDerivAt (fun u => PhyslibElectromagnetism.NLSE.x u t)
      (-deriv (deriv (PhyslibElectromagnetism.NLSE.y z)) t / 2 -
        (PhyslibElectromagnetism.NLSE.x z t ^ 2 + PhyslibElectromagnetism.NLSE.y z t ^ 2) *
          PhyslibElectromagnetism.NLSE.y z t)
      z ∧
    HasDerivAt (fun u => PhyslibElectromagnetism.NLSE.y u t)
      (deriv (deriv (PhyslibElectromagnetism.NLSE.x z)) t / 2 +
        (PhyslibElectromagnetism.NLSE.x z t ^ 2 + PhyslibElectromagnetism.NLSE.y z t ^ 2) *
          PhyslibElectromagnetism.NLSE.x z t)
      z
```
