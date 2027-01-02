# Horizon constraint of a helical Maxwell mode

Module `PhyslibElectromagnetism.Curved.HorizonMode`, source [`PhyslibElectromagnetism/Curved/HorizonMode.lean`](../../../PhyslibElectromagnetism/Curved/HorizonMode.lean).

Use two real quadratures F and G with dependence on mψ − ωv.
Their v derivatives are −ωG and ωF and their ψ derivatives are
mG and −mF. Only these derivative laws and the vacuum Maxwell
equations enter. No separated angular equation or gauge condition
is needed. The density derivative laws follow from stationarity and
axisymmetry of the actual inverse Kerr–Newman metric.

### `PhyslibElectromagnetism.Curved.Superradiance.Quadrature`

One real quadrature of a source-free Maxwell field. The sign ε
is +1 for F relative to G and −1 for G relative to F.

```lean
structure PhyslibElectromagnetism.Curved.Superradiance.Quadrature (M a Q ω : ℝ) (m : ℤ) (ε : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : Prop
```

Definition:

```lean
structure Quadrature (M a Q ω : ℝ) (m : ℤ) (ε : ℝ) (F G : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Prop where
  skew : ∀ y i j, F y i j = -F y j i
  diff : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x
  bianchi : closed F x
  vacuum : ∀ i, divergence (density M a Q F) x i = 0
  time : ∀ i j, ∂_ V₀ (fun y => F y i j) x = (-ω*ε)*G x i j
  azimuth : ∀ i j, ∂_ P₃ (fun y => F y i j) x = (m*ε)*G x i j
```

### `PhyslibElectromagnetism.Curved.Superradiance.Helical`

The two real quadratures of a monochromatic Maxwell mode.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.Helical (M a Q ω : ℝ) (m : ℤ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : Prop
```

Definition:

```lean
def Helical (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  Quadrature M a Q ω m 1 F G x ∧ Quadrature M a Q ω m (-1) G F x
```

### `PhyslibElectromagnetism.Curved.Superradiance.density_diff`

Regularity of the contravariant density follows from field
regularity, even at a root of Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.density_diff {a : ℝ}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i j) x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  DifferentiableAt ℝ (fun y => PhyslibElectromagnetism.Curved.Superradiance.density M a Q F y i j) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i j) x`

### `PhyslibElectromagnetism.Curved.Superradiance.density_phase`

Raising the indices and taking the metric density preserve the
phase law in either Killing coordinate.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.density_phase {a : ℝ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i j) x)
  {i : PhyslibElectromagnetism.Curved.Idx} (hr : i ≠ Sum.inr 0) (hu : i ≠ Sum.inr 1) {c : ℝ}
  (hd :
    ∀ (j k : PhyslibElectromagnetism.Curved.Idx),
      SpaceTime.deriv i (fun y => F y j k) x = c * G x j k)
  (j k : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv i (fun y => PhyslibElectromagnetism.Curved.Superradiance.density M a Q F y j k)
      x =
    c * PhyslibElectromagnetism.Curved.Superradiance.density M a Q G x j k
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i j) x`
- `hr : i ≠ Sum.inr 0`
- `hu : i ≠ Sum.inr 1`
- `hd : ∀ (j k : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv i (fun y => F y j k) x = c * G x j k`

### `PhyslibElectromagnetism.Curved.Superradiance.covariantPart`

Combination of v and ψ components forced by the Bianchi identity.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.covariantPart (ω : ℝ) (m : ℤ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : ℝ
```

Definition:

```lean
def covariantPart (ω : ℝ) (m : ℤ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  m*F x V₀ U₂ + ω*F x P₃ U₂
```

### `PhyslibElectromagnetism.Curved.Superradiance.contravariantPart`

Dual combination of the two radial densities from the sourced
Maxwell equation in vacuum.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.contravariantPart (M a Q ω : ℝ) (m : ℤ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : ℝ
```

Definition:

```lean
def contravariantPart (M a Q ω : ℝ) (m : ℤ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  m*density M a Q F x R₁ P₃ - ω*density M a Q F x R₁ V₀
```

### `PhyslibElectromagnetism.Curved.Superradiance.Quadrature.polar`

The two first-order polar identities follow directly from the
two Maxwell laws.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Quadrature.polar {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} {ε : ℝ}
  (H : PhyslibElectromagnetism.Curved.Superradiance.Quadrature M a Q ω m ε F G x)
  (hg : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  SpaceTime.deriv (Sum.inr 1) (fun y => F y (Sum.inl 0) (Sum.inr 2)) x =
      ε * PhyslibElectromagnetism.Curved.Superradiance.covariantPart ω m G x ∧
    SpaceTime.deriv (Sum.inr 1)
        (fun y =>
          PhyslibElectromagnetism.Curved.Superradiance.density M a Q F y (Sum.inr 1) (Sum.inr 0))
        x =
      ε * PhyslibElectromagnetism.Curved.Superradiance.contravariantPart M a Q ω m G x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Superradiance.Quadrature M a Q ω m ε F G x`
- `hg : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
