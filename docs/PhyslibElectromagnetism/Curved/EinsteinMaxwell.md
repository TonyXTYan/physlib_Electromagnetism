# Reissner–Nordström solves Einstein–Maxwell

Module `PhyslibElectromagnetism.Curved.EinsteinMaxwell`, source [`PhyslibElectromagnetism/Curved/EinsteinMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/EinsteinMaxwell.lean).

Physlib computes the Einstein tensor of a static spherical chart from
its metric. Here we compute the source independently from dA using the
same Gaussian stress convention as GRKit's electrovacuum test and EMKit.
The equations hold on the complete regular coordinate domain, including
its disconnected components. They make no assertion about singular
sources at the origin or about a continuation through chart horizons.

### `PhyslibElectromagnetism.Curved.Radial.square`

The invariant is −2E² even in a regular region with negative lapse.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.square
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime} (E : ℝ)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S) :
  PhyslibElectromagnetism.Curved.invariant (GeneralRelativity.Metrics.Spherical.ginvComp S x)
      (PhyslibElectromagnetism.Curved.Radial.radial E) =
    -2 * E ^ 2
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.Radial.stress_radial`

All sixteen stress components from the two-form. The radial pressure
is the negative of the energy density, while both transverse pressures
are positive.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.stress_radial
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {x : SpaceTime} (E : ℝ)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  8 * Real.pi *
      PhyslibElectromagnetism.Curved.stress (GeneralRelativity.Metrics.Spherical.gComp S x)
        (GeneralRelativity.Metrics.Spherical.ginvComp S x)
        (PhyslibElectromagnetism.Curved.Radial.radial E) i j =
    (if i = Sum.inl 0 ∨ i = Sum.inr 0 then -E ^ 2 else E ^ 2) *
      GeneralRelativity.Metrics.Spherical.gComp S x i j
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`

### `PhyslibElectromagnetism.Curved.Radial.stationary_coulomb`

The Coulomb potential is stationary for compactly supported variations
on the regular set of any such spherical metric with continuous lapse
away from the origin. The proof includes the integration by parts.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.stationary_coulomb
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} (Q : ℝ)
  (hf : ∀ (r : ℝ), r ≠ 0 → ContinuousAt S.metricFn r) :
  PhyslibElectromagnetism.Curved.stationary (GeneralRelativity.Metrics.Spherical.regular S)
    PhyslibElectromagnetism.Curved.Radial.weight (GeneralRelativity.Metrics.Spherical.ginvComp S)
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q))
    fun x x_1 => 0
```

Hypotheses:

- `hf : ∀ (r : ℝ), r ≠ 0 → ContinuousAt S.metricFn r`

### `PhyslibElectromagnetism.Curved.Radial.electrovac`

Einstein–Maxwell on a regular static spherical chart in geometric
units. The independent tensors here are Physlib's curvature and the
Maxwell stress of the indicated potential.

```lean
def PhyslibElectromagnetism.Curved.Radial.electrovac
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (Λ : ℝ) : Prop
```

Definition:

```lean
def electrovac (S : StaticSphericalMetric) (A : SpaceTime 3 → Form) (Λ : ℝ) : Prop :=
  stationary (regular S) weight (ginvComp S) (field A) (fun _ _ => 0) ∧
  ∀ x ∈ regular S, closed (field A) x ∧
    (∀ j, divergence (flux weight (ginvComp S) (field A)) x j = 0) ∧
    ∀ i j, (toCoordinateMetric S).einsteinComp x i j + Λ * gComp S x i j =
      8 * Real.pi * stress (gComp S x) (ginvComp S x) (field A x) i j
```

### `PhyslibElectromagnetism.Curved.Radial.einstein_maxwell_lambda`

For arbitrary mass, charge and cosmological constant, A = −Q/r dt and
f = 1 − 2M/r + Q²/r² − Λr²/3 solve all the Einstein–Maxwell equations at
r ≠ 0, f ≠ 0, sin θ ≠ 0. No symmetry is imposed on the test variations.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.einstein_maxwell_lambda (M Q Λ : ℝ) :
  PhyslibElectromagnetism.Curved.Radial.electrovac
    (GeneralRelativity.Metrics.Spherical.reissnerNordstromDeSitter M Q Λ)
    (PhyslibElectromagnetism.Curved.Radial.potential Q) Λ
```

### `PhyslibElectromagnetism.Curved.Radial.einstein_maxwell`

Full source-free Reissner–Nordström solution on Physlib's regular
chart, for every M and Q. This includes the extremal case.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.einstein_maxwell (M Q : ℝ) :
  PhyslibElectromagnetism.Curved.Radial.electrovac
    (GeneralRelativity.Metrics.Spherical.reissnerNordstrom M Q)
    (PhyslibElectromagnetism.Curved.Radial.potential Q) 0
```
