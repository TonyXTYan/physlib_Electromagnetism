# The variational source of Reissner–Nordström curvature

Module `PhyslibElectromagnetism.Curved.Source`, source [`PhyslibElectromagnetism/Curved/Source.lean`](../../../PhyslibElectromagnetism/Curved/Source.lean).

Verify both variations on the very same field. The metric variation
is local with the potential fixed. Only the electromagnetic action is
varied here. The Einstein tensor is computed from the metric by Physlib.

### `PhyslibElectromagnetism.Curved.perturbed`

The two-form tested by `actionChange` really is the exterior derivative
of the perturbed potential, wherever both potentials are differentiable.

```lean
theorem PhyslibElectromagnetism.Curved.perturbed {A : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  {u : SpaceTime → ℝ} {x : SpaceTime}
  (hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => A y i) x)
  (hu : DifferentiableAt ℝ u x) (j : PhyslibElectromagnetism.Curved.Idx) (s : ℝ) :
  PhyslibElectromagnetism.Curved.field (fun y b => A y b + if b = j then s * u y else 0) x =
    fun a b =>
    PhyslibElectromagnetism.Curved.field A x a b +
      s * PhyslibElectromagnetism.Curved.wedge j (fun i => SpaceTime.deriv i u x) a b
```

Hypotheses:

- `hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => A y i) x`
- `hu : DifferentiableAt ℝ u x`

### `PhyslibElectromagnetism.Curved.Radial.metric_variation`

For any regular point of Reissner–Nordström and any vector v the
directional derivative of the Maxwell density along δgⁱʲ = vⁱvʲ is
−√(−g) Gᵢⱼ vⁱvʲ/(16π). This computes the source without postulating T.

```lean
theorem PhyslibElectromagnetism.Curved.Radial.metric_variation {x : SpaceTime} (M Q : ℝ)
  (hx :
    x ∈
      GeneralRelativity.Metrics.Spherical.regular
        (GeneralRelativity.Metrics.Spherical.reissnerNordstrom M Q))
  (v : PhyslibElectromagnetism.Curved.Form) :
  have S := GeneralRelativity.Metrics.Spherical.reissnerNordstrom M Q;
  HasDerivAt
    (fun s =>
      have B := fun i j => GeneralRelativity.Metrics.Spherical.ginvComp S x i j + s * (v i * v j);
      PhyslibElectromagnetism.Curved.lagrangian (PhyslibElectromagnetism.Curved.measureFactor B) B
        (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Radial.potential Q) x)
        0)
    (-PhyslibElectromagnetism.Curved.Radial.weight x / (16 * Real.pi) *
      PhyslibElectromagnetism.Curved.quadratic v
        ((GeneralRelativity.Metrics.Spherical.toCoordinateMetric S).einsteinComp x))
    0
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular (GeneralRelativity.Metrics.Spherical.reissnerNordstrom M Q)`
