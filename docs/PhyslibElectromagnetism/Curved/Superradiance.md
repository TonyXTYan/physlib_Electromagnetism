# The electromagnetic superradiance condition

Module `PhyslibElectromagnetism.Curved.Superradiance`, source [`PhyslibElectromagnetism/Curved/Superradiance.lean`](../../../PhyslibElectromagnetism/Curved/Superradiance.lean).

We derive (ω − m Ω) E = ω C on a rotating horizon, with E the
inward stationary Killing energy and C the generator energy. The
latter is nonnegative and strictly positive if either transverse
field is excited at a single interior latitude. Thus superradiance
depends on the sign of the detuning. The final exterior amplification
test takes flux conservation between the horizon and exterior ports
as a separate hypothesis.

### `PhyslibElectromagnetism.Curved.Superradiance.corotating`

The integrated flux of the horizon generator.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.corotating (M a Q t h ψ : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def corotating (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) : ℝ :=
  integrated M a Q t h ψ F G V₀ + spin a h * integrated M a Q t h ψ F G P₃
```

### `PhyslibElectromagnetism.Curved.Superradiance.transverse`

Its angular density for the two real quadratures.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.transverse (M a Q t h ψ : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (u : ℝ) : ℝ
```

Definition:

```lean
def transverse (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) (u : ℝ) : ℝ :=
  average M a Q F G V₀ (sectionLine t h ψ u) +
    spin a h * average M a Q F G P₃ (sectionLine t h ψ u)
```

### `PhyslibElectromagnetism.Curved.Superradiance.transverse_eq`

The total density equals the sum of the two generator fluxes.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.transverse_eq (M a Q t h ψ : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (u : ℝ) :
  PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u =
    PhyslibElectromagnetism.Curved.Superradiance.generatorFlux M a Q h F
        (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u) +
      PhyslibElectromagnetism.Curved.Superradiance.generatorFlux M a Q h G
        (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u)
```

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.transverse_nonneg`

Nonnegativity holds separately at every regular latitude.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.transverse_nonneg {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (u : ℝ)
  (hu : u ∈ Set.Ioo (-1) 1) :
  0 ≤ PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_eq`

The open latitude interval suffices even when the coordinates
themselves have no continuous extension to the poles.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_eq {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ) :
  PhyslibElectromagnetism.Curved.Superradiance.corotating M a Q t h ψ F G =
    ∫ (u : ℝ) in Set.Ioo (-1) 1,
      PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_nonneg`

The horizon cannot supply positive outward generator energy.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_nonneg {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) :
  0 ≤ PhyslibElectromagnetism.Curved.Superradiance.corotating M a Q t h ψ F G
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_pos`

If either quadrature has nonzero generator flux anywhere on
the open section, the integrated flux is strictly positive.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.corotating_pos {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) {u : ℝ}
  (hu : u ∈ Set.Ioo (-1) 1)
  (hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0) :
  0 < PhyslibElectromagnetism.Curved.Superradiance.corotating M a Q t h ψ F G
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hu : u ∈ Set.Ioo (-1) 1`
- `hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.detuning`

Exact energy identity including zero frequency and synchronous
modes. No division by the detuning is required.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.detuning {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) :
  (ω - ↑m * PhyslibElectromagnetism.Curved.Superradiance.spin a h) *
      PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0) =
    ω * PhyslibElectromagnetism.Curved.Superradiance.corotating M a Q t h ψ F G
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.extraction_iff`

A positive-frequency transmitted mode has negative inward
stationary energy exactly below the corotation threshold.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.extraction_iff {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hw : 0 < ω) {u : ℝ}
  (hu : u ∈ Set.Ioo (-1) 1)
  (hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0) :
  PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0) < 0 ↔
    ω < ↑m * PhyslibElectromagnetism.Curved.Superradiance.spin a h
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hw : 0 < ω`
- `hu : u ∈ Set.Ioo (-1) 1`
- `hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0`

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.amplification_iff`

For exterior ports carrying the same net stationary power as
the horizon, this is precisely the criterion for amplification.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.amplification_iff {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hw : 0 < ω) {u : ℝ}
  (hu : u ∈ Set.Ioo (-1) 1)
  (hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0)
  {incoming outgoing : ℝ}
  (net :
    incoming - outgoing =
      PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0)) :
  incoming < outgoing ↔ ω < ↑m * PhyslibElectromagnetism.Curved.Superradiance.spin a h
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hw : 0 < ω`
- `hu : u ∈ Set.Ioo (-1) 1`
- `hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0`
- `net : incoming - outgoing = PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0)`
