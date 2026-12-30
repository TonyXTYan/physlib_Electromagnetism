# Superradiant amplification at infinity

Module `PhyslibElectromagnetism.Curved.FarAmplification`, source [`PhyslibElectromagnetism/Curved/FarAmplification.lean`](../../../PhyslibElectromagnetism/Curved/FarAmplification.lean).

Use the two transverse components of F and Σ F raised. The
incoming and outgoing combinations reduce in a flat end to
the characteristic sums and differences of the transverse
fields. Their squared difference gives the exact stationary
power even before taking the limit. It is sufficient to have L²
limits of the angular amplitude envelopes, since the phase need
not converge. Existence of modes with such limits is separate.

### `PhyslibElectromagnetism.Curved.Superradiance.portPower`

The half sums and half differences for one quadrature, with
the angular coframe factors appropriate to u = cos θ. Here s is
+1 for inward and −1 for outward propagation.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.portPower (M a Q : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) (s : ℝ) : ℝ
```

Definition:

```lean
def portPower (M a Q : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (s : ℝ) :=
  let z := Real.sqrt (1 - x U₂ ^ 2)
  ((z * F x V₀ U₂ + s * density M a Q F x R₁ U₂ / z) / 2)^2 +
    ((F x V₀ P₃ / z + s * z * density M a Q F x R₁ P₃) / 2)^2
```

### `PhyslibElectromagnetism.Curved.Superradiance.portPower_sub`

The displacement between the two positive densities is the
inward stationary Killing flux at every finite radius.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.portPower_sub
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (M a Q : ℝ)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i)
  (hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2) :
  PhyslibElectromagnetism.Curved.Superradiance.portPower M a Q F x 1 -
      PhyslibElectromagnetism.Curved.Superradiance.portPower M a Q F x (-1) =
    PhyslibElectromagnetism.Curved.Superradiance.radial M a Q F x (Sum.inl 0)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
- `hy : 0 < 1 - x.val 3 (Sum.inr 1) ^ 2`

### `PhyslibElectromagnetism.Curved.Superradiance.envelope`

Angular amplitude envelope of the two quadratures.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.envelope (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (t ψ s r u : ℝ) : ℝ
```

Definition:

```lean
def envelope (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ s r u : ℝ) :=
  Real.sqrt (portPower M a Q F (sectionLine t r ψ u) s +
    portPower M a Q G (sectionLine t r ψ u) s)
```

### `PhyslibElectromagnetism.Curved.Superradiance.envelope_sub`

Energy balance of the incident and scattered envelopes.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.envelope_sub {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ r u : ℝ}
  (q :
    PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G
      (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t r ψ u))
  (hu : u ∈ Set.Ioo (-1) 1) :
  PhyslibElectromagnetism.Curved.Superradiance.envelope M a Q F G t ψ 1 r u ^ 2 -
      PhyslibElectromagnetism.Curved.Superradiance.envelope M a Q F G t ψ (-1) r u ^ 2 =
    PhyslibElectromagnetism.Curved.Superradiance.average M a Q F G (Sum.inl 0)
      (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t r ψ u)
```

Hypotheses:

- `q : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t r ψ u)`
- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Superradiance.EnvelopeSpace`

Finite total angular power per unit azimuth.

```lean
abbrev PhyslibElectromagnetism.Curved.Superradiance.EnvelopeSpace :
  AddSubgroup (ℝ →ₘ[MeasureTheory.volume.restrict (Set.Ioo (-1) 1)] ℝ)
```

Definition:

```lean
abbrev EnvelopeSpace := Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))
```

### `PhyslibElectromagnetism.Curved.Superradiance.FarTrace`

An L² trace at infinity of the actual field envelope, with no
phase choice or assumed relation between the two ends.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.FarTrace (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (t ψ s : ℝ)
  (A : ↥PhyslibElectromagnetism.Curved.Superradiance.EnvelopeSpace) : Prop
```

Definition:

```lean
def FarTrace (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ s : ℝ) (A : EnvelopeSpace) :=
  ∃ f : ℝ → EnvelopeSpace, Tendsto f atTop (𝓝 A) ∧
    ∀ᶠ r in atTop, ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      f r u = envelope M a Q F G t ψ s r u
```

### `PhyslibElectromagnetism.Curved.Superradiance.far_balance`

The horizon flux is exactly the power difference of the
asymptotic incident and scattered traces.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.far_balance {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  {A B : ↥PhyslibElectromagnetism.Curved.Superradiance.EnvelopeSpace}
  (shells :
    ∀ (R : ℝ), h < R → PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R)
  (hi : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ 1 A)
  (ho : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ (-1) B) :
  ‖A‖ ^ 2 - ‖B‖ ^ 2 =
    PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0)
```

Hypotheses:

- `shells : ∀ (R : ℝ), h < R → PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R`
- `hi : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ 1 A`
- `ho : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ (-1) B`

### `PhyslibElectromagnetism.Curved.Superradiance.far_amplification_iff`

Amplification at infinity is equivalent to the superradiant
frequency band, given a regular transmitted helical Maxwell mode
and the two far traces. No flux balance is postulated.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.far_amplification_iff {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ u : ℝ}
  {A B : ↥PhyslibElectromagnetism.Curved.Superradiance.EnvelopeSpace}
  (shells :
    ∀ (R : ℝ), h < R → PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R)
  (hi : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ 1 A)
  (ho : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ (-1) B)
  (q : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hw : 0 < ω)
  (hu : u ∈ Set.Ioo (-1) 1)
  (hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0) :
  ‖A‖ ^ 2 < ‖B‖ ^ 2 ↔ ω < ↑m * PhyslibElectromagnetism.Curved.Superradiance.spin a h
```

Hypotheses:

- `shells : ∀ (R : ℝ), h < R → PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R`
- `hi : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ 1 A`
- `ho : PhyslibElectromagnetism.Curved.Superradiance.FarTrace M a Q F G t ψ (-1) B`
- `q : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hw : 0 < ω`
- `hu : u ∈ Set.Ioo (-1) 1`
- `hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0`
