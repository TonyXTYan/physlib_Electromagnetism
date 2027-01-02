# Geometric optics from the vacuum Maxwell residual

Module `PhyslibElectromagnetism.Curved.GeometricOptics`, source [`PhyslibElectromagnetism/Curved/GeometricOptics.lean`](../../../PhyslibElectromagnetism/Curved/GeometricOptics.lean).

In a smooth chart, consider a real potential a sin(ωS + δ)/ω with fixed
amplitude and phase. The frequency scale ω tends to +∞. We test both
quadratures at the event of interest. This is a single-phase expansion
away from caustics. The hypothesis is decay of the actual densitised
Maxwell residual. We compute its coefficients by differentiating the wave.

The ray convention follows GRKit's grkit-metric/src/metric.rs,
`geodesic_rhs`, with signature (−,+,+,+), G = c = 1. In particular
p is a covector, the ray velocity is g⁻¹p and E = −p₀. Physlib provides
the chart derivatives and equality of mixed partials. The link from
the Maxwell residual to the Hamiltonian equations is developed here.

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam`

A local smooth wave profile and background. The inverse metric gi
and density w = √(−det g) enter independently. The expansion itself
needs no signature assumption.

```lean
structure PhyslibElectromagnetism.Curved.GeometricOptics.Beam : Type
```

Definition:

```lean
structure Beam where
  S : SpaceTime 3 → ℝ
  a : SpaceTime 3 → Form
  w : SpaceTime 3 → ℝ
  gi : SpaceTime 3 → Tensor
  phase : ContDiff ℝ 2 S
  amplitude (i : Idx) : ContDiff ℝ 2 (fun x => a x i)
  volume : Differentiable ℝ w
  metric (i j : Idx) : Differentiable ℝ (fun x => gi x i j)
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.p`

Wave covector dS.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.p
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def p (x : SpaceTime 3) (i : Idx) := ∂_ i B.S x
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.v`

Contravariant ray velocity.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.v
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def v (x : SpaceTime 3) (i : Idx) := ∑ j, B.gi x i j * B.p x j
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.u`

Raised polarisation amplitude.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.u
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def u (x : SpaceTime 3) (i : Idx) := ∑ j, B.gi x i j * B.a x j
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave`

Real potential. The additive phase is chosen to be δ at x₀.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x₀ : SpaceTime) (ω «δ» : ℝ)
  (x : SpaceTime) (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def wave (x₀ : SpaceTime 3) (ω δ : ℝ) (x : SpaceTime 3) (j : Idx) :=
  B.a x j * (ω⁻¹ * Real.sin (ω * (B.S x - B.S x₀) + δ))
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.H`

Leading contravariant field density w(v ∧ u).

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.H
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def H (x : SpaceTime 3) (i j : Idx) :=
  B.w x * (B.v x i * B.u x j - B.u x i * B.v x j)
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.D`

Subleading field density from the amplitude gradient.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.D
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def D := flux B.w B.gi (field B.a)
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.residual`

Actual source-free equation evaluated on the oscillating potential.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.residual
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) (ω «δ» : ℝ) : ℝ
```

Definition:

```lean
def residual (x : SpaceTime 3) (j : Idx) (ω δ : ℝ) :=
  divergence (flux B.w B.gi (field (B.wave x ω δ))) x j
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave_field`

Exact two-term expansion of the exterior derivative.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave_field
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x₀ x : SpaceTime) {ω : ℝ} (hω : ω ≠ 0)
  («δ» : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx) :
  have φ := ω * (B.S x - B.S x₀) + «δ»;
  PhyslibElectromagnetism.Curved.field (B.wave x₀ ω «δ») x i j =
    (B.p x i * B.a x j - B.p x j * B.a x i) * Real.cos φ +
      PhyslibElectromagnetism.Curved.field B.a x i j * (ω⁻¹ * Real.sin φ)
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave_flux`

Raising both indices and multiplying by the volume factor gives
the two field densities H and D, without differentiating the metric yet.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.wave_flux
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x₀ : SpaceTime) {ω : ℝ} (hω : ω ≠ 0)
  («δ» : ℝ) :
  PhyslibElectromagnetism.Curved.flux B.w B.gi
      (PhyslibElectromagnetism.Curved.field (B.wave x₀ ω «δ»)) =
    fun x i j =>
    have φ := ω * (B.S x - B.S x₀) + «δ»;
    B.H x i j * Real.cos φ + B.D x i j * (ω⁻¹ * Real.sin φ)
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.principal`

Principal Maxwell coefficient.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.principal
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def principal (x : SpaceTime 3) (j : Idx) := ∑ i, B.p x i * B.H x i j
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.transport`

The next coefficient includes derivatives of the metric and density.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.transport
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def transport (x : SpaceTime 3) (j : Idx) :=
  divergence B.H x j + ∑ i, B.p x i * B.D x i j
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.expansion`

Exact residual at every nonzero frequency, with its remainder.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.expansion
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) {ω : ℝ} (hω : ω ≠ 0) («δ» : ℝ) :
  B.residual x j ω «δ» =
    -ω * Real.sin «δ» * B.principal x j + Real.cos «δ» * B.transport x j +
      ω⁻¹ * Real.sin «δ» * PhyslibElectromagnetism.Curved.divergence B.D x j
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Vacuum`

The densitised current required by this wave tends to zero in
each quadrature. No assumption is made about the coefficients.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Vacuum
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : Prop
```

Definition:

```lean
def Vacuum (x : SpaceTime 3) : Prop :=
  ∀ j δ, Tendsto (fun ω => B.residual x j ω δ) atTop (𝓝 0)
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.vacuum_iff`

Necessary and sufficient conditions for a vanishing residual.
The component in phase gives transport and the quadrature component
gives the principal symbol.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.vacuum_iff
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} :
  B.Vacuum x ↔
    (∀ (j : PhyslibElectromagnetism.Curved.Idx), B.principal x j = 0) ∧
      ∀ (j : PhyslibElectromagnetism.Curved.Idx), B.transport x j = 0
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Lit`

Exclude nodes and pure-gauge leading potentials by testing the
leading electromagnetic field density itself.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Lit
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : Prop
```

Definition:

```lean
def Lit (B : Beam) (x : SpaceTime 3) := ∃ i j, B.H x i j ≠ 0
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.null_transverse`

A nonzero field satisfying the leading Maxwell equation has null
wave covector and transverse polarisation.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.null_transverse
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime}
  (h : ∀ (j : PhyslibElectromagnetism.Curved.Idx), B.principal x j = 0) (lit : B.Lit x) :
  ∑ i, B.p x i * B.v x i = 0 ∧ ∑ i, B.p x i * B.u x i = 0
```

Hypotheses:

- `h : ∀ (j : PhyslibElectromagnetism.Curved.Idx), B.principal x j = 0`
- `lit : B.Lit x`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Region`

An illuminated, asymptotically source-free neighbourhood in the chart.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Region
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : Prop
```

Definition:

```lean
def Region (B : Beam) (x : SpaceTime 3) :=
  ∀ᶠ y in 𝓝 x, B.Vacuum y ∧ B.Lit y
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Metric`

Covariant metric on the chart. The inverse identity is only
required locally, so a chart singularity elsewhere is harmless.

```lean
structure PhyslibElectromagnetism.Curved.GeometricOptics.Beam.Metric
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : Type
```

Definition:

```lean
structure Metric (B : Beam) (x : SpaceTime 3) where
  g : SpaceTime 3 → Tensor
  smooth (i j : Idx) : Differentiable ℝ (fun y => g y i j)
  symm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i
  dual (i j : Idx) : B.gi x i j = B.gi x j i
  inverse : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ l, g y i l * B.gi y l j) = if i = j then 1 else 0
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.force`

Momentum derivative on GRKit's affine geodesic right-hand side.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.force
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} (M : B.Metric x)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def force (j : Idx) :=
  (∑ i, ∑ l, ∂_ j (fun y => M.g y i l) x * B.v x i * B.v x l) / 2
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.geodesic`

The Maxwell eikonal enforces Hamilton's momentum equation. In
particular cyclic coordinates have constant momentum along the ray.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.geodesic
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} (M : B.Metric x)
  (h : B.Region x) (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i, B.v x i * SpaceTime.deriv i (fun y => B.p y j) x =
    PhyslibElectromagnetism.Curved.GeometricOptics.Beam.force M j
```

Hypotheses:

- `h : B.Region x`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.tangent`

The tangent vector corresponding to GRKit's first four ordinary
differential equations dxⁱ/dλ = vⁱ.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.tangent
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def tangent (B : Beam) (x : SpaceTime 3) : SpaceTime 3 :=
  ∑ i : Idx, B.v x i • Lorentz.Vector.basis i
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.momentum`

Every integral curve of the raised phase gradient follows the
remaining four GRKit equations for its covariant momentum.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.momentum
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {γ : ℝ → SpaceTime} {t : ℝ}
  (N : B.Metric (γ t)) (h : B.Region (γ t)) (ray : HasDerivAt γ (B.tangent (γ t)) t)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => B.p (γ s) j) (PhyslibElectromagnetism.Curved.GeometricOptics.Beam.force N j)
    t
```

Hypotheses:

- `h : B.Region (γ t)`
- `ray : HasDerivAt γ (B.tangent (γ t)) t`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.divW`

Divergence times the volume density.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.divW
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam)
  (z : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime) : ℝ
```

Definition:

```lean
def divW (B : Beam) (z : SpaceTime 3 → Form) (x : SpaceTime 3) :=
  ∑ i, ∂_ i (fun y => B.w y * z y i) x
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.parallel`

The metric-lowered derivative of the polarisation vector along
the ray. The three derivatives of g are twice the Christoffel symbol
of the first kind, in GRKit's convention.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.parallel
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} (M : B.Metric x)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def parallel (j : Idx) :=
  ∑ i, ∑ l, B.v x i * (M.g x j l * ∂_ i (fun y => B.u y l) x +
    (∂_ i (fun y => M.g y j l) x + ∂_ l (fun y => M.g y j i) x -
      ∂_ j (fun y => M.g y i l) x) * B.u x l / 2)
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.polarisation`

Polarisation transport in arbitrary coordinates. The only deviation
from parallel transport after geometric dilution lies in the direction
p, invisible to p ∧ a. In Lorenz gauge div(wu) = 0 that term vanishes.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.polarisation
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} (M : B.Metric x)
  (h : B.Region x) (j : PhyslibElectromagnetism.Curved.Idx) :
  2 * B.w x * PhyslibElectromagnetism.Curved.GeometricOptics.Beam.parallel M j +
      B.divW B.v x * B.a x j =
    B.divW B.u x * B.p x j
```

Hypotheses:

- `h : B.Region x`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.intensity`

Squared polarisation norm, proportional to the photon intensity.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.intensity
  (B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam) (x : SpaceTime) : ℝ
```

Definition:

```lean
def intensity (B : Beam) (x : SpaceTime 3) := ∑ i, B.a x i * B.u x i
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.photon_current`

The photon current is conserved. This is the density equation
∂ᵢ(w I vⁱ) = 0, also valid when the longitudinal gauge term is nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.photon_current
  {B : PhyslibElectromagnetism.Curved.GeometricOptics.Beam} {x : SpaceTime} (M : B.Metric x)
  (h : B.Region x) : B.divW (fun y i => B.intensity y * B.v y i) x = 0
```

Hypotheses:

- `h : B.Region x`

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane`

A unit x-polarised plane wave travelling along +z in Minkowski space.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane :
  PhyslibElectromagnetism.Curved.GeometricOptics.Beam
```

Definition:

```lean
def plane : Beam where
  S y := y Z₃ - y T₀
  a _ i := if i = X₁ then 1 else 0
  w _ := 1
  gi _ i j := if i = j then (if i = T₀ then -1 else 1) else 0
  phase := (SpaceTime.contDiff_coord Z₃ 2).sub (SpaceTime.contDiff_coord T₀ 2)
  amplitude _ := contDiff_const
  volume := differentiable_const _
  metric _ _ := differentiable_const _
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane_region`

The plane wave is everywhere illuminated and satisfies both
asymptotic equations. The leading density has nonzero tx component.

```lean
theorem PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane_region (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane.Region x
```

### `PhyslibElectromagnetism.Curved.GeometricOptics.Beam.planeMetric`

The flat metric provides the inverse data required for geodesic
motion and transport at every event of the example.

```lean
def PhyslibElectromagnetism.Curved.GeometricOptics.Beam.planeMetric (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.GeometricOptics.Beam.plane.Metric x
```

Definition:

```lean
def planeMetric (x : SpaceTime 3) : plane.Metric x where
  g := plane.gi
  smooth := plane.metric
  symm := Eventually.of_forall (fun _ i j => by
    by_cases e : i = j
    · subst j; rfl
    · simp [plane, e, Ne.symm e])
  dual i j := by
    by_cases e : i = j
    · subst j; rfl
    · simp [plane, e, Ne.symm e]
  inverse := Eventually.of_forall (fun _ i j => by
    simp [plane]
    split_ifs <;> simp_all)
```
