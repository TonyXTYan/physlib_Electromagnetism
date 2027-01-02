# Simultaneous angular and frequency scattering

Module `PhyslibElectromagnetism.Curved.AllChannels`, source [`PhyslibElectromagnetism/Curved/AllChannels.lean`](../../../PhyslibElectromagnetism/Curved/AllChannels.lean).

Use the indices of Angular.sphereBasis, omit the monopole and
double for the two parities. At fixed degree and |m| the radial
operator is scalar in the angular variables. Thus the same law
works for the real sine and cosine pair as for the complex pair.
We realise the real angular pair as Maxwell fields.

### `PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex`

One signed azimuthal order, degree offset and parity.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex : Type
```

Definition:

```lean
abbrev RadiationIndex := {p : ℤ × ℕ // 0 < p.1.natAbs + p.2} × Bool
```

### `PhyslibElectromagnetism.Curved.SphericalWave.degree`

Angular degree after excluding the scalar monopole.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.degree
  (c : PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex) : ℕ
```

Definition:

```lean
def degree (c : RadiationIndex) := c.1.val.1.natAbs + c.1.val.2
```

### `PhyslibElectromagnetism.Curved.SphericalWave.channelAt`

The physical real angular channel at a fixed frequency.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.channelAt
  (c : PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  PhyslibElectromagnetism.Curved.SphericalWave.Channel
```

Definition:

```lean
def channelAt (c : RadiationIndex) (w : Frequency) : Channel where
  degree := degree c
  order := c.1.val.1.natAbs
  sine := decide (c.1.val.1 < 0)
  electric := c.2
  frequency := w
  degree_pos := c.1.property
  allowed := Nat.le_add_right _ _
  phase_ok e := Int.natAbs_pos.mpr (ne_of_lt (of_decide_eq_true e))
  positive := w.property
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Radiation`

The full two-ended radiative Hilbert space of channel spectra.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.Radiation
  (μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  AddSubgroup (PreLp fun x => ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ))
```

Definition:

```lean
abbrev Radiation (μ : Measure Frequency) := lp (fun _ : RadiationIndex => Spectrum μ) 2
```

### `PhyslibElectromagnetism.Curved.SphericalWave.direct`

Pointwise action of the fibrewise spectral isometries.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.direct
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency}
  (U :
    PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex →
      ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ) ≃ₗᵢ[ℂ]
        ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ))
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Radiation μ)) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.Radiation μ)
```

Definition:

```lean
def direct (U : RadiationIndex → Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ)
    (a : Radiation μ) : Radiation μ :=
  ⟨fun i => U i (a i), Memℓp.of_norm (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp a).norm)⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.fullScattering`

All angular channels of both polarisations at once, with an
arbitrary positive-frequency spectral measure.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.fullScattering {M : ℝ} (hM : 0 < M)
  (μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.Radiation μ) ≃ₗᵢ[ℂ]
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.Radiation μ)
```

Definition:

```lean
def fullScattering (hM : 0 < M) (μ : Measure Frequency) :
    Radiation μ ≃ₗᵢ[ℂ] Radiation μ where
  toFun := direct fun i => spectralScattering (degree i) hM μ
  invFun := direct fun i => (spectralScattering (degree i) hM μ).symm
  left_inv a := by
    apply lp.ext
    exact funext fun i => (spectralScattering (degree i) hM μ).symm_apply_apply (a i)
  right_inv a := by
    apply lp.ext
    exact funext fun i => (spectralScattering (degree i) hM μ).apply_symm_apply (a i)
  map_add' a b := by
    apply lp.ext
    exact funext fun i => map_add (spectralScattering (degree i) hM μ) (a i) (b i)
  map_smul' z a := by
    apply lp.ext
    exact funext fun i => map_smul (spectralScattering (degree i) hM μ) z (a i)
  norm_map' a := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) a]
    simp [direct]
```

### `PhyslibElectromagnetism.Curved.SphericalWave.fullScattering_iff`

The entire graph of the continuous-frequency operator is
characterised by radial solutions and their vacuum Maxwell fields.
A common exceptional set in frequency suffices for every channel.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.fullScattering_iff
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} {M : ℝ}
  (hM : 0 < M) (a b : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Radiation μ)) :
  b = (PhyslibElectromagnetism.Curved.SphericalWave.fullScattering hM μ) a ↔
    ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ,
      ∀ (i : PhyslibElectromagnetism.Curved.SphericalWave.RadiationIndex),
        ∃ m n,
          PhyslibElectromagnetism.Curved.SphericalWave.Harmonic
              (PhyslibElectromagnetism.Curved.SphericalWave.degree i) M (↑w) m n
              ((↑↑(↑a i) w).ofLp 0) ((↑↑(↑a i) w).ofLp 1) ((↑↑(↑b i) w).ofLp 1)
              ((↑↑(↑b i) w).ofLp 0) ∧
            ∀ (x : SpaceTime),
              2 * M < GeneralRelativity.Metrics.Spherical.radius x →
                0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
                  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                    (GeneralRelativity.Metrics.Spherical.schwarzschild M)
                    ((PhyslibElectromagnetism.Curved.SphericalWave.channelAt i w).field M m n) x
```

Hypotheses:

- `hM : 0 < M`
