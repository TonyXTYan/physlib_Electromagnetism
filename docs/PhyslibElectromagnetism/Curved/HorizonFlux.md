# Electromagnetic flux on a rotating Kerr–Newman horizon

Module `PhyslibElectromagnetism.Curved.HorizonFlux`, source [`PhyslibElectromagnetism/Curved/HorizonFlux.lean`](../../../PhyslibElectromagnetism/Curved/HorizonFlux.lean).

Use the regular advanced chart (v,r,u,ψ), u = cos θ. Work in
G = c = 1 and Gaussian units, with all flux densities multiplied by
4π. Positive stationary energy is into the hole. The angular momentum
flux into the hole is minus the ψ component. At Δ = 0 the generator
χ = ∂ᵥ + Ω ∂ψ is normal to the horizon. Its flux is nonnegative for
every electromagnetic field, including superradiant modes.

### `PhyslibElectromagnetism.Curved.Superradiance.spin`

Signed angular velocity of a horizon at radius h.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.spin (a h : ℝ) : ℝ
```

Definition:

```lean
def spin (a h : ℝ) := a / (h^2+a^2)
```

### `PhyslibElectromagnetism.Curved.Superradiance.Horizon`

A nonzero horizon radius. The argument works for either simple
root and also for a double root in the advanced chart.

```lean
structure PhyslibElectromagnetism.Curved.Superradiance.Horizon (M a Q h : ℝ) : Prop
```

Definition:

```lean
structure Horizon (M a Q h : ℝ) : Prop where
  root : delta M a Q h = 0
  nonzero : h ≠ 0
```

### `PhyslibElectromagnetism.Curved.Superradiance.density`

The contravariant electromagnetic field density in advanced coordinates.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.density (M a Q : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def density (M a Q : ℝ) (F : SpaceTime 3 → Tensor) :=
  flux (weight a) (Ingoing.inverse M a Q) F
```

### `PhyslibElectromagnetism.Curved.Superradiance.radial`

Mixed radial stress density with the Gaussian factor removed.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.radial (M a Q : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def radial (M a Q : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) :=
  mixed (density M a Q F x) (F x) R₁ j
```

### `PhyslibElectromagnetism.Curved.Superradiance.radial_stress`

The radial current is computed from the Maxwell stress obtained
by metric variation.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.radial_stress {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Superradiance.radial M a Q F x j =
    4 * Real.pi * PhyslibElectromagnetism.Curved.Rotating.weight a x *
      ∑ i,
        PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x (Sum.inr 0) i *
          PhyslibElectromagnetism.Curved.stress
            (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x)
            (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x) (F x) i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Superradiance.generatorFlux`

Generator energy per unit coordinate area, scaled by 4π.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.generatorFlux (M a Q h : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : ℝ
```

Definition:

```lean
def generatorFlux (M a Q h : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  radial M a Q F x V₀ + spin a h * radial M a Q F x P₃
```

### `PhyslibElectromagnetism.Curved.Superradiance.scale_pos`

The physical horizon scale is positive.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.scale_pos {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h)
  (hr : x.val 3 (Sum.inr 0) = h) : 0 < PhyslibElectromagnetism.Curved.Rotating.weight a x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hr : x.val 3 (Sum.inr 0) = h`

### `PhyslibElectromagnetism.Curved.Superradiance.flux_row`

Mixed flux for an arbitrary linear combination of the two symmetries.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.flux_row
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (M a Q : ℝ)
  (hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i) (b : ℝ) :
  PhyslibElectromagnetism.Curved.Superradiance.radial M a Q F x (Sum.inl 0) +
      b * PhyslibElectromagnetism.Curved.Superradiance.radial M a Q F x (Sum.inr 2) =
    PhyslibElectromagnetism.Curved.Superradiance.density M a Q F x (Sum.inr 0) (Sum.inr 1) *
        (F x (Sum.inl 0) (Sum.inr 1) + b * F x (Sum.inr 2) (Sum.inr 1)) +
      (PhyslibElectromagnetism.Curved.Superradiance.density M a Q F x (Sum.inr 0) (Sum.inr 2) -
          b *
            PhyslibElectromagnetism.Curved.Superradiance.density M a Q F x (Sum.inr 0)
              (Sum.inl 0)) *
        F x (Sum.inl 0) (Sum.inr 2)
```

Hypotheses:

- `hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`

### `PhyslibElectromagnetism.Curved.Superradiance.generator_flux_eq`

The generator flux is a sum of the two physical transverse
squares. All dependence on unconstrained radial components cancels.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.generator_flux_eq {M a Q h : ℝ}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hr : x.val 3 (Sum.inr 0) = h)
  (hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2)
  (hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i) :
  PhyslibElectromagnetism.Curved.Superradiance.generatorFlux M a Q h F x =
    (1 - x.val 3 (Sum.inr 1) ^ 2) /
          (PhyslibElectromagnetism.Curved.Rotating.weight a x * (h ^ 2 + a ^ 2)) *
        ((h ^ 2 + a ^ 2) * F x (Sum.inl 0) (Sum.inr 1) + a * F x (Sum.inr 2) (Sum.inr 1)) ^ 2 +
      PhyslibElectromagnetism.Curved.Rotating.weight a x /
          ((h ^ 2 + a ^ 2) * (1 - x.val 3 (Sum.inr 1) ^ 2)) *
        F x (Sum.inl 0) (Sum.inr 2) ^ 2
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hr : x.val 3 (Sum.inr 0) = h`
- `hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2`
- `hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`

### `PhyslibElectromagnetism.Curved.Superradiance.generator_nonneg`

Pointwise positivity of energy relative to the horizon generator.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.generator_nonneg {M a Q h : ℝ}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hr : x.val 3 (Sum.inr 0) = h)
  (hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2)
  (hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i) :
  0 ≤ PhyslibElectromagnetism.Curved.Superradiance.generatorFlux M a Q h F x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hr : x.val 3 (Sum.inr 0) = h`
- `hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2`
- `hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
