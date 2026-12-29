# Normal convergence of Maxwell field expansions

Module `PhyslibElectromagnetism.Curved.WaveSeries`, source [`PhyslibElectromagnetism/Curved/WaveSeries.lean`](../../../PhyslibElectromagnetism/Curved/WaveSeries.lean).

Use the field strengths directly. On an open connected patch assume
component convergence at one event and a summable uniform majorant for
the first derivatives. The field series is then differentiable, with
both vacuum laws. The metric may vary across the patch. No separate
bound for derivatives of the density is needed.

### `PhyslibElectromagnetism.Curved.SphericalWave.series`

Sum the two-form components over the discrete mode labels.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.series.{u_1} {ι : Type u_1}
  (F : ι → SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def series (F : ι → SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j : Idx) :=
  ∑' n, F n x i j
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Dominated`

A summable bound on the first derivatives of one component.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.Dominated.{u_1} {ι : Type u_1} (s : Set SpaceTime)
  (f : ι → SpaceTime → ℝ) : Prop
```

Definition:

```lean
def Dominated (s : Set (SpaceTime 3)) (f : ι → SpaceTime 3 → ℝ) : Prop :=
  ∃ u : ι → ℝ, Summable u ∧ ∀ n, ∀ y ∈ s, ‖fderiv ℝ (f n) y‖ ≤ u n
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Normal`

Assumptions for normal reconstruction. Only one point of absolute
convergence of each component is needed on a preconnected patch.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.Normal.{u_1} {ι : Type u_1} (s : Set SpaceTime)
  (F : ι → SpaceTime → PhyslibElectromagnetism.Curved.Tensor) : Prop
```

Definition:

```lean
structure Normal (s : Set (SpaceTime 3)) (F : ι → SpaceTime 3 → Tensor) : Prop where
  point : ∃ x ∈ s, ∀ i j, Summable (fun n => F n x i j)
  bound : ∀ i j, Dominated s (fun n y => F n y i j)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.coefficient`

Factor multiplying one coordinate component in the diagonal
metric, including the full volume element.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.coefficient
  (S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric)
  (i j : PhyslibElectromagnetism.Curved.Idx) (x : SpaceTime) : ℝ
```

Definition:

```lean
def coefficient (S : StaticSphericalMetric) (i j : Idx) (x : SpaceTime 3) :=
  Radial.weight x * (ginvComp S x i i * ginvComp S x j j)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.coeff_diff`

The static metric factor is differentiable on the regular chart
whenever the metric function is differentiable.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.coeff_diff {x : SpaceTime}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x))
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  DifferentiableAt ℝ (PhyslibElectromagnetism.Curved.SphericalWave.coefficient S i j) x
```

Hypotheses:

- `hx : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`

### `PhyslibElectromagnetism.Curved.SphericalWave.Normal.vacuum`

Termwise reconstruction preserves both ordered Maxwell equations.
The input solutions can have different frequencies and angular modes.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Normal.vacuum.{u_1} {ι : Type u_1} {s : Set SpaceTime}
  {x : SpaceTime} {F : ι → SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {S : GeneralRelativity.Metrics.Spherical.StaticSphericalMetric}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Normal s F) (ho : IsOpen s)
  (hc : IsPreconnected s)
  (hv : ∀ (n : ι), ∀ y ∈ s, PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (F n) y)
  (hx : x ∈ s) (hr : x ∈ GeneralRelativity.Metrics.Spherical.regular S)
  (hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S
    (PhyslibElectromagnetism.Curved.SphericalWave.series F) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Normal s F`
- `ho : IsOpen s`
- `hc : IsPreconnected s`
- `hv : ∀ (n : ι), ∀ y ∈ s, PhyslibElectromagnetism.Curved.SphericalWave.Vacuum S (F n) y`
- `hx : x ∈ s`
- `hr : x ∈ GeneralRelativity.Metrics.Spherical.regular S`
- `hf : DifferentiableAt ℝ S.metricFn (GeneralRelativity.Metrics.Spherical.radius x)`
