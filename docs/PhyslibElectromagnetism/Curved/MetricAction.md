# Metric formulation of the coupled variation

Module `PhyslibElectromagnetism.Curved.MetricAction`, source [`PhyslibElectromagnetism/Curved/MetricAction.lean`](../../../PhyslibElectromagnetism/Curved/MetricAction.lean).

For a path of coordinate metrics use its own curvature at every parameter.
The local formula is valid for arbitrary symmetric inverse-metric velocities.
On a compact region the surface integral vanishes when the induced connection
perturbation is C¹ with support inside the region. To differentiate under
the integral we require continuous density and continuous dependence of
its first parameter derivative on parameter and position.

### `PhyslibElectromagnetism.Curved.Gravity.metric_coupled`

Full first variation along a smooth family of metrics with the two-form
held fixed. The inverse-metric velocity can be any symmetric tensor.
The divergence contains the induced change of the Levi-Civita connection.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.metric_coupled {C : ℝ → GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular (C 0) x)
  (hc : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x)
  (hm : ∀ᶠ (t : ℝ) in nhds 0, x ∈ (C t).domain 3) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i)
  {D : PhyslibElectromagnetism.Curved.Tensor} (hd : HasDerivAt (fun t => (C t).ginvComp x) D 0) :
  HasDerivAt
    (fun t =>
      PhyslibElectromagnetism.Curved.Gravity.coupled Λ ((C t).ginvComp x) ((C t).ricciComp x) (F x))
    ((PhyslibElectromagnetism.Curved.Gravity.weight (C 0) x *
          PhyslibElectromagnetism.Curved.Gravity.pair D
            (PhyslibElectromagnetism.Curved.Gravity.residual (C 0) Λ F x) +
        PhyslibElectromagnetism.Curved.Gravity.surface (C 0)
          (PhyslibElectromagnetism.Curved.Gravity.induced C) x) /
      (16 * Real.pi))
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular (C 0) x`
- `hc : PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x`
- `hm : ∀ᶠ (t : ℝ) in nhds 0, x ∈ (C t).domain 3`
- `hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
- `hd : HasDerivAt (fun t => (C t).ginvComp x) D 0`

### `PhyslibElectromagnetism.Curved.Gravity.metric_stationary`

Integrating along actual metrics, the first variation vanishes at
a solution for perturbations with compactly supported induced connection.
The open set W contains the tested region at parameter zero.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.metric_stationary
  {C : ℝ → GeneralRelativity.CoordinateMetric}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {Λ : ℝ} {U K : Set SpaceTime}
  {W : Set (ℝ × SpaceTime)} (h : PhyslibElectromagnetism.Curved.Gravity.Patch (C 0) F U)
  (hc : IsCompact K) (hu : K ⊆ U) (hw : IsOpen W) (hk : ∀ x ∈ K, (0, x) ∈ W)
  (hm : ∀ x ∈ K, ∀ᶠ (t : ℝ) in nhds 0, x ∈ (C t).domain 3)
  (hg : ∀ x ∈ K, PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x)
  (hd : ∀ x ∈ K, DifferentiableAt ℝ (fun t => (C t).ginvComp x) 0)
  (hl :
    ∀ (a i j : PhyslibElectromagnetism.Curved.Idx),
      ContDiff ℝ 1 fun y => PhyslibElectromagnetism.Curved.Gravity.induced C y a i j)
  (hs :
    ∀ (a i j : PhyslibElectromagnetism.Curved.Idx),
      (tsupport fun y => PhyslibElectromagnetism.Curved.Gravity.induced C y a i j) ⊆ K)
  (hp :
    PhyslibElectromagnetism.Curved.Gravity.Parametric W fun t z =>
      PhyslibElectromagnetism.Curved.Gravity.coupled Λ ((C t).ginvComp z) ((C t).ricciComp z) (F z))
  (he :
    ∀ x ∈ K,
      ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.Gravity.residual (C 0) Λ F x i j = 0) :
  HasDerivAt
    (fun t =>
      ∫ (z : SpaceTime) in K,
        PhyslibElectromagnetism.Curved.Gravity.coupled Λ ((C t).ginvComp z) ((C t).ricciComp z)
          (F z))
    0 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch (C 0) F U`
- `hc : IsCompact K`
- `hu : K ⊆ U`
- `hw : IsOpen W`
- `hk : ∀ x ∈ K, (0, x) ∈ W`
- `hm : ∀ x ∈ K, ∀ᶠ (t : ℝ) in nhds 0, x ∈ (C t).domain 3`
- `hg : ∀ x ∈ K, PhyslibElectromagnetism.Curved.Gravity.SmoothConnection C x`
- `hd : ∀ x ∈ K, DifferentiableAt ℝ (fun t => (C t).ginvComp x) 0`
- `hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), ContDiff ℝ 1 fun y => PhyslibElectromagnetism.Curved.Gravity.induced C y a i j`
- `hs : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), (tsupport fun y => PhyslibElectromagnetism.Curved.Gravity.induced C y a i j) ⊆ K`
- `hp : PhyslibElectromagnetism.Curved.Gravity.Parametric W fun t z => PhyslibElectromagnetism.Curved.Gravity.coupled Λ ((C t).ginvComp z) ((C t).ricciComp z) (F z)`
- `he : ∀ x ∈ K, ∀ (i j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.Gravity.residual (C 0) Λ F x i j = 0`
