# Moving radial multipole sources in Schwarzschild

Module `PhyslibElectromagnetism.Curved.MovingMultipole`, source [`PhyslibElectromagnetism/Curved/MovingMultipole.lean`](../../../PhyslibElectromagnetism/Curved/MovingMultipole.lean).

Fix an electromagnetic radiative degree ℓ > 0. The weight m is the
coefficient of a radial point source per unit parameter in the reduced
equation, integrated over a finite interval. Its relation to a full
four-current depends on the multipole projection. The subtraction here
is the direct part of this one-dimensional propagator. A sum over
angular modes and a four-dimensional singular-field prescription
would be additional steps.

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.time`

Coordinate time reconstructed from the null clocks.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.time (A B : ℝ ≃o ℝ) (s : ℝ) : ℝ
```

Definition:

```lean
def time (A B : ℝ ≃o ℝ) (s : ℝ) := (A s + B s)/2
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt`

Source in areal radius, with the given tortoise trajectory.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt (A B : ℝ ≃o ℝ) (M s : ℝ) : ℝ
```

Definition:

```lean
def radiusAt (A B : ℝ ≃o ℝ) (M s : ℝ) := areal M (position A B s)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.affine`

A constant positive null-coordinate speed, with arbitrary origin.
A pair of these clocks gives trajectories with any constant radial
tortoise speed strictly below the speed of light.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.affine (a v : ℝ) (hv : 0 < v) : ℝ ≃o ℝ
```

Definition:

```lean
def affine (a v : ℝ) (hv : 0 < v) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ v hv).trans (OrderIso.addLeft a)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.affine_rate`

The affine family realises every admissible rate.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.affine_rate (a v : ℝ) (hv : 0 < v) (s : ℝ) :
  HasDerivAt (⇑(PhyslibElectromagnetism.Curved.NullGreen.Worldline.affine a v hv)) v s
```

Hypotheses:

- `hv : 0 < v`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.timelike`

Positive clock rates imply an actual timelike radial trajectory
in the Schwarzschild metric.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.timelike {A B : ℝ ≃o ℝ} {M τ i j : ℝ}
  (hM : 0 < M) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ) (hi : 0 < i) (hj : 0 < j) :
  have f :=
    (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn
      (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ);
  -f * deriv (PhyslibElectromagnetism.Curved.NullGreen.Worldline.time A B) τ ^ 2 +
        f⁻¹ * deriv (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M) τ ^ 2 =
      -f * i * j ∧
    -f * i * j < 0
```

Hypotheses:

- `hM : 0 < M`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hj : 0 < j`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.history`

The unsubtracted moving signal equals the convolution of the
Schwarzschild impulse response on the simultaneous spatial slice.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.history {M : ℝ} (hM : 0 < M) (A B : ℝ ≃o ℝ)
  (m : ℝ → ℝ) (l : ℕ) (τ L r : ℝ) :
  PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m
      (PhyslibElectromagnetism.Curved.NullGreen.barrier M l) τ 0 L r =
    ∫ (s : ℝ) in L..τ,
      m s *
        PhyslibElectromagnetism.Curved.NullGreen.response M l
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M s)
          (PhyslibElectromagnetism.Curved.NullGreen.areal M
            (PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B τ + r))
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.time A B τ -
            PhyslibElectromagnetism.Curved.NullGreen.Worldline.time A B s)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.jump`

Difference of the outer and inner derivatives with respect to
tortoise displacement at the source.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.jump (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def jump (f : ℝ → ℝ) := derivWithin f (Ioi 0) 0 - derivWithin f (Iio 0) 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.moving_jump`

In coordinate-time parametrisation the moving delta source produces
the jump −m/(1−v²), where v = dx/dt. The smooth history cancels.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.moving_jump {A B : ℝ ≃o ℝ} {M τ v L : ℝ}
  {m : ℝ → ℝ} {l : ℕ} (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hL : L < τ)
  (hA : HasDerivAt (⇑A) (1 - v) τ) (hB : HasDerivAt (⇑B) (1 + v) τ) (hv : |v| < 1) :
  PhyslibElectromagnetism.Curved.NullGreen.Worldline.jump
      (PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m
        (PhyslibElectromagnetism.Curved.NullGreen.barrier M l) τ 0 L) =
    -m τ / (1 - v ^ 2)
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `hm : Continuous m`
- `hL : L < τ`
- `hA : HasDerivAt (⇑A) (1 - v) τ`
- `hB : HasDerivAt (⇑B) (1 + v) τ`
- `hv : |v| < 1`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.regular_derivative`

With the direct wave removed, differentiation at the moving charge
is two-sided. In areal coordinates it equals the integrated tortoise
derivative divided by f, including the correct redshift factor.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.regular_derivative {A B : ℝ ≃o ℝ} {M τ i j L : ℝ}
  {m : ℝ → ℝ} {l : ℕ} (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hL : L < τ)
  (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ) (hi : 0 < i) (hj : 0 < j) :
  HasDerivAt
    (fun r =>
      PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m
        (PhyslibElectromagnetism.Curved.NullGreen.barrier M l) τ 1 L
        (PhyslibElectromagnetism.Curved.Interaction.phase M 1 r -
          PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B τ))
    (PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B m
        (PhyslibElectromagnetism.Curved.NullGreen.barrier M l) τ L /
      (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn
        (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ))
    (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ)
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `hm : Continuous m`
- `hL : L < τ`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hj : 0 < j`
