# Maxwell separation at every azimuthal order

Module `PhyslibElectromagnetism.Curved.VectorHarmonic`, source [`PhyslibElectromagnetism/Curved/VectorHarmonic.lean`](../../../PhyslibElectromagnetism/Curved/VectorHarmonic.lean).

Differentiate the five independent entries of the metric-weighted
field on a static spherical background. The charge and radial equations
cancel by the angular curl construction. The two remaining equations
are multiples of the same radial Regge–Wheeler operator as at k = 0.
Work in the chart sin θ > 0 with G = c = 1.

### `PhyslibElectromagnetism.Curved.SphericalWave.angular`

Direction of the angular divergence, with its first index raised
and multiplied by sin θ.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.angular (l k : ℕ) («δ» : ℝ) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def angular (x : SpaceTime 3) (j : Idx) : ℝ :=
  if j = θ₂ then P l k (polar x) * Angular.slope k δ (x φ₃)
  else if j = φ₃ then -(Q l k (polar x) / Real.sin (polar x)) * phase k δ (x φ₃)
  else 0
```

### `PhyslibElectromagnetism.Curved.SphericalWave.residual`

All four divergences from dA for arbitrary real phase and order.
No nonzero-mode or non-node assumption is needed in this direction.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.residual {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x))
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) (ω : ℝ)
  (ht : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0)))
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.divergence
      (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
        (GeneralRelativity.Metrics.Spherical.ginvComp S)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m)))
      x j =
    m.T (x.val 3 (Sum.inl 0)) * PhyslibElectromagnetism.Curved.SphericalWave.angular l k «δ» x j /
        S.metricFn (GeneralRelativity.Metrics.Spherical.radius x) *
      PhyslibElectromagnetism.Curved.Multipole.radial l m S ω
        (GeneralRelativity.Metrics.Spherical.radius x)
```

Hypotheses:

- `hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
- `ht : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.SphericalWave.vacuum`

Any separated radial solution produces vacuum fields in both
parity sectors, with the same frequency, radial mode and azimuthal order.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.vacuum {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (l k : ℕ) («δ» : ℝ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x))
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x))
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) (ω : ℝ)
  (ht : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0)))
  (h :
    PhyslibElectromagnetism.Curved.Multipole.radial l m S ω
        (GeneralRelativity.Metrics.Spherical.radius x) =
      0) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m))
      x ∧
    PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S
      (PhyslibElectromagnetism.Curved.SphericalWave.star S
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.SphericalWave.potential l k «δ» m)))
      x
```

Hypotheses:

- `hR : ContDiffAt ℝ 2 m.R (GeneralRelativity.Metrics.Spherical.radius x)`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
- `ht : deriv (deriv m.T) (x.val 3 (Sum.inl 0)) = -ω ^ 2 * m.T (x.val 3 (Sum.inl 0))`
- `h : PhyslibElectromagnetism.Curved.Multipole.radial l m S ω (GeneralRelativity.Metrics.Spherical.radius x) = 0`
