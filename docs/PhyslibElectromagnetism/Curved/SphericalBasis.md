# Completeness and Parseval on the sphere

Module `PhyslibElectromagnetism.Curved.SphericalBasis`, source [`PhyslibElectromagnetism/Curved/SphericalBasis.lean`](../../../PhyslibElectromagnetism/Curved/SphericalBasis.lean).

Use the iterated Hilbert space L²(dx; L²(dφ/(2π))) with x = cos θ.
Thus the area measure is divided by 2π. Index by the signed azimuthal
number m and n ≥ 0, so ℓ = |m| + n. The monopole is present in this
scalar basis. The radiative Maxwell sectors omit that one coefficient.

### `PhyslibElectromagnetism.Curved.Angular.azimuthPositive`

The azimuthal period is 2π radians.

```lean
instance PhyslibElectromagnetism.Curved.Angular.azimuthPositive : Fact (0 < 2 * Real.pi)
```

### `PhyslibElectromagnetism.Curved.Angular.Azimuth`

Complex functions of azimuth in normalised Haar measure.

```lean
abbrev PhyslibElectromagnetism.Curved.Angular.Azimuth :
  AddSubgroup (AddCircle (2 * Real.pi) →ₘ[AddCircle.haarAddCircle] ℂ)
```

Definition:

```lean
abbrev Azimuth := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))
```

### `PhyslibElectromagnetism.Curved.Angular.SphereData`

Scalar angular data in iterated spherical area measure.

```lean
abbrev PhyslibElectromagnetism.Curved.Angular.SphereData :
  AddSubgroup
    ({ x //
        x ∈
          PhyslibElectromagnetism.Curved.Angular.Latitude } →ₘ[PhyslibElectromagnetism.Curved.Angular.latMeasure]
      ↥PhyslibElectromagnetism.Curved.Angular.Azimuth)
```

Definition:

```lean
abbrev SphereData := Lp Azimuth 2 latMeasure
```

### `PhyslibElectromagnetism.Curved.Angular.sector`

The azimuthal Fourier coefficient as a polar function.

```lean
def PhyslibElectromagnetism.Curved.Angular.sector (m : ℤ)
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData) :
  ↥PhyslibElectromagnetism.Curved.Angular.Polar
```

Definition:

```lean
def sector (m : ℤ) (f : SphereData) : Polar :=
  (innerSL ℂ (fourierBasis (T := 2 * Real.pi) m)).compLp f
```

### `PhyslibElectromagnetism.Curved.Angular.tensorMode`

L² outer product of a polar function with an azimuthal exponential.

```lean
def PhyslibElectromagnetism.Curved.Angular.tensorMode (m : ℤ)
  (g : ↥PhyslibElectromagnetism.Curved.Angular.Polar) :
  ↥PhyslibElectromagnetism.Curved.Angular.SphereData
```

Definition:

```lean
def tensorMode (m : ℤ) (g : Polar) : SphereData :=
  (ContinuousLinearMap.toSpanSingleton ℂ (fourierBasis (T := 2 * Real.pi) m)).compLp g
```

### `PhyslibElectromagnetism.Curved.Angular.harmonic`

The normalised complex scalar spherical harmonics with degree
|m| + n and order m. The polar phase is (−sin θ)^|m|.

```lean
def PhyslibElectromagnetism.Curved.Angular.harmonic (p : ℤ × ℕ) :
  ↥PhyslibElectromagnetism.Curved.Angular.SphereData
```

Definition:

```lean
def harmonic (p : ℤ × ℕ) := tensorMode p.1 (unitPolar p.1.natAbs p.2)
```

### `PhyslibElectromagnetism.Curved.Angular.sector_ae`

The abstract sector function is given by the actual Fourier
integral for almost every latitude.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.sector_ae (m : ℤ)
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData) :
  ∀ᵐ (x :
    { x //
      x ∈
        PhyslibElectromagnetism.Curved.Angular.Latitude }) ∂PhyslibElectromagnetism.Curved.Angular.latMeasure,
    ↑↑(PhyslibElectromagnetism.Curved.Angular.sector m f) x = fourierCoeff (↑↑(↑↑f x)) m
```

### `PhyslibElectromagnetism.Curved.Angular.fourier_phase`

Real and imaginary parts of the azimuthal exponential for k ≥ 0
are the two real phases used by the Maxwell scattering fields.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.fourier_phase (k : ℕ) (φ : ℝ) :
  have z := (fourier ↑k) ↑φ;
  z.re = PhyslibElectromagnetism.Curved.Angular.phase k 0 φ ∧
    z.im = PhyslibElectromagnetism.Curved.Angular.phase k (-Real.pi / 2) φ
```

### `PhyslibElectromagnetism.Curved.Angular.tensor_inner`

Spherical analysis is azimuthal Fourier analysis followed by the
polar inner product in the corresponding sector.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.tensor_inner (m : ℤ)
  (g : ↥PhyslibElectromagnetism.Curved.Angular.Polar)
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData) :
  inner ℂ (PhyslibElectromagnetism.Curved.Angular.tensorMode m g) f =
    inner ℂ g (PhyslibElectromagnetism.Curved.Angular.sector m f)
```

### `PhyslibElectromagnetism.Curved.Angular.harmonic_orthonormal`

Joint orthonormality in signed azimuth and degree.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.harmonic_orthonormal :
  Orthonormal ℂ PhyslibElectromagnetism.Curved.Angular.harmonic
```

### `PhyslibElectromagnetism.Curved.Angular.harmonic_total`

Joint completeness. The argument first recovers each polar
coefficient as an L² vector, then uses countability to recover all
azimuthal coefficients at almost every latitude simultaneously.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.harmonic_total
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData)
  (h : ∀ (p : ℤ × ℕ), inner ℂ (PhyslibElectromagnetism.Curved.Angular.harmonic p) f = 0) : f = 0
```

Hypotheses:

- `h : ∀ (p : ℤ × ℕ), inner ℂ (PhyslibElectromagnetism.Curved.Angular.harmonic p) f = 0`

### `PhyslibElectromagnetism.Curved.Angular.harmonic_complete`

Triviality of the spherical orthogonal complement.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.harmonic_complete :
  (Submodule.span ℂ (Set.range PhyslibElectromagnetism.Curved.Angular.harmonic))ᗮ = ⊥
```

### `PhyslibElectromagnetism.Curved.Angular.sphereBasis`

Unitary spherical Fourier transform on the entire scalar space.

```lean
def PhyslibElectromagnetism.Curved.Angular.sphereBasis :
  HilbertBasis (ℤ × ℕ) ℂ ↥PhyslibElectromagnetism.Curved.Angular.SphereData
```

Definition:

```lean
def sphereBasis : HilbertBasis (ℤ × ℕ) ℂ SphereData :=
  HilbertBasis.mkOfOrthogonalEqBot harmonic_orthonormal harmonic_complete
```

### `PhyslibElectromagnetism.Curved.Angular.sphere_reconstruction`

L² reconstruction in the explicitly separated spherical modes.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.sphere_reconstruction
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData) :
  HasSum
    (fun p =>
      inner ℂ (PhyslibElectromagnetism.Curved.Angular.harmonic p) f •
        PhyslibElectromagnetism.Curved.Angular.harmonic p)
    f
```

### `PhyslibElectromagnetism.Curved.Angular.sphere_parseval`

Parseval with the squared area norm and all signed orders.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.sphere_parseval
  (f : ↥PhyslibElectromagnetism.Curved.Angular.SphereData) :
  HasSum (fun p => ‖inner ℂ (PhyslibElectromagnetism.Curved.Angular.harmonic p) f‖ ^ 2) (‖f‖ ^ 2)
```
