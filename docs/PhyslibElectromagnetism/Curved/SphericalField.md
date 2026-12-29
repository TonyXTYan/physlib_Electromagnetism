# Magnetic vector spherical harmonics as Maxwell potentials

Module `PhyslibElectromagnetism.Curved.SphericalField`, source [`PhyslibElectromagnetism/Curved/SphericalField.lean`](../../../PhyslibElectromagnetism/Curved/SphericalField.lean).

On a static spherical spacetime with G = c = 1, signature (−,+,+,+)
and coordinates (t,r,θ,φ), use the angular covector

  (P / sin θ) ∂φY dθ − Q Y dφ,

where P = Pₗᵏ(cos θ), Q = sin θ ∂θP and Y = cos(kφ + δ). This is the
angular dual of the gradient, with sign fixed by the axisymmetric
potential in Multipole. Compute the two-form from this potential, then
raise its indices and multiply by the invariant measure. The chart
excludes the poles. The radial equation is not used in these steps.

### `PhyslibElectromagnetism.Curved.SphericalWave.separated`

Separated product in the four spherical coordinates.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.separated (a b c d : ℝ → ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def separated (a b c d : ℝ → ℝ) (x : SpaceTime 3) :=
  a (x t₀) * b (radius x) * c (polar x) * d (x φ₃)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.partial_eq`

Differentiate all four factors using Physlib coordinate derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.partial_eq {x : SpaceTime} {a b c d : ℝ → ℝ}
  {a' b' c' d' : ℝ} (ha : HasDerivAt a a' (x.val 3 (Sum.inl 0)))
  (hb : HasDerivAt b b' (GeneralRelativity.Metrics.Spherical.radius x))
  (hc : HasDerivAt c c' (GeneralRelativity.Metrics.Spherical.polar x))
  (hd : HasDerivAt d d' (x.val 3 (Sum.inr 2))) (i : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv i (PhyslibElectromagnetism.Curved.SphericalWave.separated a b c d) x =
    (((a' * if i = Sum.inl 0 then 1 else 0) * b (GeneralRelativity.Metrics.Spherical.radius x) +
              a (x.val 3 (Sum.inl 0)) * (b' * if i = Sum.inr 0 then 1 else 0)) *
            c (GeneralRelativity.Metrics.Spherical.polar x) +
          a (x.val 3 (Sum.inl 0)) * b (GeneralRelativity.Metrics.Spherical.radius x) *
            (c' * if i = Sum.inr 1 then 1 else 0)) *
        d (x.val 3 (Sum.inr 2)) +
      a (x.val 3 (Sum.inl 0)) * b (GeneralRelativity.Metrics.Spherical.radius x) *
          c (GeneralRelativity.Metrics.Spherical.polar x) *
        (d' * if i = Sum.inr 2 then 1 else 0)
```

Hypotheses:

- `ha : HasDerivAt a a' (x.val 3 (Sum.inl 0))`
- `hb : HasDerivAt b b' (GeneralRelativity.Metrics.Spherical.radius x)`
- `hc : HasDerivAt c c' (GeneralRelativity.Metrics.Spherical.polar x)`
- `hd : HasDerivAt d d' (x.val 3 (Sum.inr 2))`

### `PhyslibElectromagnetism.Curved.SphericalWave.potential`

Angular potential with an arbitrary azimuthal phase.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.potential (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (x : SpaceTime 3) (i : Idx) :=
  if i = θ₂ then separated m.T m.R (fun θ => P l k θ / Real.sin θ) (Angular.slope k δ) x
  else if i = φ₃ then -separated m.T m.R (Q l k) (phase k δ) x
  else 0
```

### `PhyslibElectromagnetism.Curved.SphericalWave.axisymmetric`

Order zero and zero phase recover the existing axial potential.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.axisymmetric (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) :
  PhyslibElectromagnetism.Curved.SphericalWave.potential l 0 0 m =
    PhyslibElectromagnetism.Curved.Multipole.potential l m
```

### `PhyslibElectromagnetism.Curved.SphericalWave.smooth`

Component regularity of the four-potential near a regular latitude.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.smooth {x : SpaceTime} (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hr : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hs : Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ≠ 0)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  ContDiffAt ℝ 2 (fun z => PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m z i) x
```

Hypotheses:

- `hr : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hs : Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ≠ 0`

### `PhyslibElectromagnetism.Curved.SphericalWave.skew`

Sparse skew array with no time-radial entry.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.skew (tθ tφ rθ rφ θφ : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def skew (tθ tφ rθ rφ θφ : ℝ) (i j : Idx) :=
  let A (u v : Idx) :=
    if v = θ₂ then if u = t₀ then tθ else if u = r₁ then rθ else 0
    else if v = φ₃ then if u = t₀ then tφ else if u = r₁ then rφ
      else if u = θ₂ then θφ else 0
    else 0
  A i j - A j i
```

### `PhyslibElectromagnetism.Curved.SphericalWave.two_form`

The actual dA. The angular component is λ sin θ times the scalar
harmonic, where λ = ℓ(ℓ+1), independently of k.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.two_form {x : SpaceTime} (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hr : DifferentiableAt ℝ m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hs : Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ≠ 0) :
  PhyslibElectromagnetism.Curved.field
      (PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m) x =
    PhyslibElectromagnetism.Curved.SphericalWave.skew
      (PhyslibElectromagnetism.Curved.SphericalWave.separated (deriv m.T) m.R
        (fun θ => PhyslibElectromagnetism.Curved.Angular.P l k θ / Real.sin θ)
        (PhyslibElectromagnetism.Curved.Angular.slope k «δ») x)
      (-PhyslibElectromagnetism.Curved.SphericalWave.separated (deriv m.T) m.R
          (PhyslibElectromagnetism.Curved.Angular.Q l k)
          (PhyslibElectromagnetism.Curved.Angular.phase k «δ») x)
      (PhyslibElectromagnetism.Curved.SphericalWave.separated m.T (deriv m.R)
        (fun θ => PhyslibElectromagnetism.Curved.Angular.P l k θ / Real.sin θ)
        (PhyslibElectromagnetism.Curved.Angular.slope k «δ») x)
      (-PhyslibElectromagnetism.Curved.SphericalWave.separated m.T (deriv m.R)
          (PhyslibElectromagnetism.Curved.Angular.Q l k)
          (PhyslibElectromagnetism.Curved.Angular.phase k «δ») x)
      (PhyslibElectromagnetism.Curved.SphericalWave.separated m.T m.R
        (fun θ =>
          PhyslibElectromagnetism.Curved.Angular.eigen l * Real.sin θ *
            PhyslibElectromagnetism.Curved.Angular.P l k θ)
        (PhyslibElectromagnetism.Curved.Angular.phase k «δ») x)
```

Hypotheses:

- `hr : DifferentiableAt ℝ m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hs : Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ≠ 0`

### `PhyslibElectromagnetism.Curved.SphericalWave.density`

Nonzero upper triangle of the density √(−det g) Fⁱʲ.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.density (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def density (S : StaticSphericalMetric) (x : SpaceTime 3) :=
  let A := fun r => m.R r / S.metricFn r
  let B := fun θ => Q l k θ / Real.sin θ
  let C := fun r => m.R r / r^2
  skew (-separated (deriv m.T) A (P l k) (Angular.slope k δ) x)
    (separated (deriv m.T) A B (phase k δ) x)
    (separated m.T (m.momentum S) (P l k) (Angular.slope k δ) x)
    (-separated m.T (m.momentum S) B (phase k δ) x)
    (separated m.T C (fun θ => eigen l * P l k θ) (phase k δ) x)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.flux_eq`

Computing the coordinate density in the positively oriented polar chart.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.flux_eq {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hr : DifferentiableAt ℝ m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
      (GeneralRelativity.Metrics.Spherical.ginvComp S)
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m))
      x =
    PhyslibElectromagnetism.Curved.SphericalWave.density l k «δ» m S x
```

Hypotheses:

- `hr : DifferentiableAt ℝ m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
