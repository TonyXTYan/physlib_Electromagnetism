# Continuous-frequency realisation by exterior Maxwell modes

Module `PhyslibElectromagnetism.Curved.SpectralProfiles`, source [`PhyslibElectromagnetism/Curved/SpectralProfiles.lean`](../../../PhyslibElectromagnetism/Curved/SpectralProfiles.lean).

The transfer columns determine both demodulated radial data at each
radius. The formula is jointly continuous in the two incident waves
and positive frequency, hence measurable even for L² inputs. Its
limits at both radial ends are the physical incident and outgoing
amplitudes. All fields here are frequency-domain fields.

### `PhyslibElectromagnetism.Curved.SphericalWave.pack`

Assemble two complex amplitudes in a Euclidean port vector.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.pack (a b : ℂ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def pack (a b : ℂ) : Ports := WithLp.toLp 2 ![a,b]
```

### `PhyslibElectromagnetism.Curved.SphericalWave.pack_sq`

The two components have the usual sum of powers.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.pack_sq (a b : ℂ) :
  ‖PhyslibElectromagnetism.Curved.SphericalWave.pack a b‖ ^ 2 = Complex.normSq a + Complex.normSq b
```

### `PhyslibElectromagnetism.Curved.SphericalWave.pack_continuous`

Continuity of the two-component assembly.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.pack_continuous :
  Continuous fun z => PhyslibElectromagnetism.Curved.SphericalWave.pack z.1 z.2
```

### `PhyslibElectromagnetism.Curved.SphericalWave.travelling`

The travelling amplitudes of a pair of real quadratures.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.travelling (x y : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def travelling (x y : ℝ × ℝ) := pack (inward x y) (outward x y)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.travelling_continuous`

Continuity of the change between the two radial descriptions.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.travelling_continuous :
  Continuous fun p => PhyslibElectromagnetism.Curved.SphericalWave.travelling p.1 p.2
```

### `PhyslibElectromagnetism.Curved.SphericalWave.radialPorts`

Local amplitudes using the actual field and its tortoise momentum.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.radialPorts
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω r : ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def radialPorts (m n : Mode) (M ω r : ℝ) :=
  travelling (data m M ω r) (data n M ω r)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.radial_limit`

The original trace condition gives strong convergence of the
two travelling amplitudes at an individual frequency.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.radial_limit {M ω : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B : ℂ} {F : Filter ℝ}
  (h : PhyslibElectromagnetism.Curved.Interaction.ports m n M ω F A B) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.SphericalWave.radialPorts m n M ω) F
    (nhds (PhyslibElectromagnetism.Curved.SphericalWave.pack A B))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.ports m n M ω F A B`

### `PhyslibElectromagnetism.Curved.SphericalWave.propagate`

Local port amplitudes from the two transfer columns.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.propagate {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) (r : ℝ) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def propagate (w : Frequency) (v : Ports) (r : ℝ) : Ports :=
  let p := flow l hM w (1,0) (compact M r)
  let q := flow l hM w (0,1) (compact M r)
  let T := fibre l hM w v 1
  travelling (combine p q (realData T (v 1))) (combine p q (imagData T (v 1)))
```

### `PhyslibElectromagnetism.Curved.SphericalWave.propagate_eq`

The local formula agrees with every harmonic solution having
these incident data throughout the regular exterior.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.propagate_eq {M r : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} (l : ℕ) (hM : 0 < M)
  {w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency}
  {v : PhyslibElectromagnetism.Curved.SphericalWave.Ports}
  (h :
    PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M (↑w) m n (v.ofLp 0) (v.ofLp 1)
      (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 1)
      (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 0))
  (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.SphericalWave.propagate l hM w v r =
    PhyslibElectromagnetism.Curved.SphericalWave.radialPorts m n M (↑w) r
```

Hypotheses:

- `hM : 0 < M`
- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M (↑w) m n (v.ofLp 0) (v.ofLp 1) (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 1) (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 0)`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.SphericalWave.propagate_continuous`

Continuous dependence on the spectral data at every fixed
exterior event.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.propagate_continuous {M r : ℝ} (l : ℕ) (hM : 0 < M)
  (hr : 2 * M < r) :
  Continuous fun p => PhyslibElectromagnetism.Curved.SphericalWave.propagate l hM p.1 p.2 r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.SphericalWave.observe`

Compose a continuous observation of frequency and ports with
a square-integrable spectrum.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.observe
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} {E : Type}
  [TopologicalSpace E]
  {f :
    ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency ×
        PhyslibElectromagnetism.Curved.SphericalWave.Ports →
      E}
  (hf : Continuous f) (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  MeasureTheory.AEStronglyMeasurable (fun w => f (w, ↑↑a w)) μ
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibElectromagnetism.Curved.SphericalWave.propagate_measurable`

Measurability of the actual port coefficients at any fixed
exterior radius.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.propagate_measurable {M r : ℝ}
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} (l : ℕ)
  (hM : 0 < M) (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) (hr : 2 * M < r) :
  MeasureTheory.AEStronglyMeasurable
    (fun w => PhyslibElectromagnetism.Curved.SphericalWave.propagate l hM w (↑↑a w) r) μ
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.SphericalWave.fibre_solution`

The two quadratures are realised for every input at every
frequency, including values chosen on a null set.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.fibre_solution {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  ∃ m n,
    PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M (↑w) m n (v.ofLp 0) (v.ofLp 1)
      (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 1)
      (((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v).ofLp 0)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.spectral_realisation`

Realisation of arbitrary square-integrable spectra by radial
solutions with measurable travelling amplitudes, both output traces
and both vacuum Maxwell parities for every angular order.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.spectral_realisation {M : ℝ}
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} (l : ℕ)
  (hM : 0 < M) (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  ∃ m n,
    (∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ,
        PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M (↑w) (m w) (n w) ((↑↑a w).ofLp 0)
          ((↑↑a w).ofLp 1)
          ((↑↑((PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM μ) a) w).ofLp
            1)
          ((↑↑((PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM μ) a) w).ofLp
            0)) ∧
      (∀ (r : ℝ),
          2 * M < r →
            MeasureTheory.AEStronglyMeasurable
              (fun w =>
                PhyslibElectromagnetism.Curved.SphericalWave.radialPorts (m w) (n w) M (↑w) r)
              μ) ∧
        ∀ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) (k : ℕ) («δ» : ℝ)
          (x : SpaceTime),
          2 * M < GeneralRelativity.Metrics.Spherical.radius x →
            0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
              PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                  (GeneralRelativity.Metrics.Spherical.schwarzschild M)
                  (PhyslibElectromagnetism.Curved.SphericalWave.wave l k «δ» (m w) (n w)) x ∧
                PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                  (GeneralRelativity.Metrics.Spherical.schwarzschild M)
                  (PhyslibElectromagnetism.Curved.SphericalWave.electricWave M l k «δ» (m w) (n w))
                  x
```

Hypotheses:

- `hM : 0 < M`
