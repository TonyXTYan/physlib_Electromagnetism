# Superposition of polarised spherical waves

Module `PhyslibElectromagnetism.Curved.Superposition`, source [`PhyslibElectromagnetism/Curved/Superposition.lean`](../../../PhyslibElectromagnetism/Curved/Superposition.lean).

Finite sums commute with the Maxwell operator on the regular chart,
including when both parities, all azimuthal orders or different time
frequencies occur at once. The differentiated field density retains
the metric and volume factors. The same proof also covers fields that
are not supplied through a potential.

### `PhyslibElectromagnetism.Curved.SphericalWave.of_potential`

A C² potential with vanishing Maxwell divergence defines a vacuum
solution on a regular static chart with differentiable lapse factor.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.of_potential {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x))
  (hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x)
  (hd :
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
            (GeneralRelativity.Metrics.Spherical.ginvComp S)
            (PhyslibElectromagnetism.Curved.field A))
          x j =
        0) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (PhyslibElectromagnetism.Curved.field A) x
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
- `hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`
- `hd : ∀ (j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight (GeneralRelativity.Metrics.Spherical.ginvComp S) (PhyslibElectromagnetism.Curved.field A)) x j = 0`

### `PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.add`

Sum of two solutions.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.add
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x)
  (g : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S G x) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (F + G) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x`
- `g : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S G x`

### `PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.scale`

Multiplication by a constant real amplitude.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.scale
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x) (c : ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (c • F) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x`

### `PhyslibElectromagnetism.Curved.SphericalWave.vacuum_sum`

Superposition over an arbitrary finite set of solutions.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.vacuum_sum.{u_1} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric} {ι : Type u_1}
  {f : ι → SpaceTime → PhyslibElectromagnetism.Curved.Tensor} (s : Finset ι)
  (h : ∀ i ∈ s, PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (f i) x) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (∑ i ∈ s, f i) x
```

Hypotheses:

- `h : ∀ i ∈ s, PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (f i) x`

### `PhyslibElectromagnetism.Curved.SphericalWave.rotate`

Duality rotation by a constant angle, with electric and magnetic
parity interchanged at a quarter turn.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.rotate
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (α : ℝ) :
  SpaceTime → PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def rotate (S : StaticSphericalMetric) (F : SpaceTime 3 → Tensor) (α : ℝ) :=
  Real.cos α • F + Real.sin α • star S F
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.rotate`

A duality rotation preserves both vacuum equations.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Vacuum.rotate
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x)
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) (α : ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S
    (PhyslibElectromagnetism.Curved.SphericalWave.rotate S F α) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S F x`
- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : ContinuousAt S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
