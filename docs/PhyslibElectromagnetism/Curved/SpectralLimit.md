# Strong radial asymptotics of finite-power spectra

Module `PhyslibElectromagnetism.Curved.SpectralLimit`, source [`PhyslibElectromagnetism/Curved/SpectralLimit.lean`](../../../PhyslibElectromagnetism/Curved/SpectralLimit.lean).

Pass from pointwise radial limits to convergence in spectral power.
The integrating factor from WaveLimits controls the travelling
amplitudes uniformly in radius. For packets supported above any
positive cutoff this is an integrable majorant, without any upper
frequency bound. The convergence proved here concerns the radial
spectral data at the two ends.

### `PhyslibElectromagnetism.Curved.SphericalWave.radial_bound`

Bound all travelling amplitudes by the two limiting horizon
amplitudes using the radial energy envelope.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.radial_bound {M ω r : ℝ} {l : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B T R : ℂ}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R) (hM : 0 < M) (hw : 0 < ω)
  (hr : 2 * M < r) :
  ‖PhyslibElectromagnetism.Curved.SphericalWave.radialPorts m n M ω r‖ ^ 2 ≤
    ‖PhyslibElectromagnetism.Curved.SphericalWave.pack T B‖ ^ 2 *
      Real.exp (PhyslibElectromagnetism.Curved.Angular.eigen l / ω / (2 * M))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R`
- `hM : 0 < M`
- `hw : 0 < ω`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.SphericalWave.endpointPair`

Directional endpoint for a pair of incident and outgoing spectra.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.endpointPair (horizon : Bool)
  (v w : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def endpointPair (horizon : Bool) (v w : Ports) :=
  if horizon then pack (w 1) (v 1) else pack (v 0) (w 0)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.radialEnd`

The selected radial-end filter.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.radialEnd (M : ℝ) (horizon : Bool) : Filter ℝ
```

Definition:

```lean
def radialEnd (M : ℝ) (horizon : Bool) := if horizon then 𝓝[>] (2*M) else atTop
```

### `PhyslibElectromagnetism.Curved.SphericalWave.propagate_limit`

The travelling pair reaches the correct traces at both ends.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.propagate_limit {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) (horizon : Bool) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.SphericalWave.propagate l hM w v)
    (PhyslibElectromagnetism.Curved.SphericalWave.radialEnd M horizon)
    (nhds
      (PhyslibElectromagnetism.Curved.SphericalWave.endpointPair horizon v
        ((PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) v)))
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.predicted`

The predicted asymptotic pair, expressed directly in the input
data without picking representatives of the L² output.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.predicted {M : ℝ} (l : ℕ) (hM : 0 < M) (horizon : Bool)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def predicted (horizon : Bool) (w : Frequency) (v : Ports) :=
  endpointPair horizon v (fibre l hM w v)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.strong_asymptotics`

Strong radial convergence at the horizon and infinity for any
square-integrable spectrum with a positive lower frequency cutoff.
There is no upper cutoff, regularity or compact-support condition.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.strong_asymptotics {M : ℝ}
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} (l : ℕ)
  (hM : 0 < M) (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) (horizon : Bool)
  {b : ℝ} (hb : 0 < b)
  (ha : ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ, b ≤ ↑w ∨ ↑↑a w = 0) :
  Filter.Tendsto
    (fun r =>
      ∫ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency),
        ‖PhyslibElectromagnetism.Curved.SphericalWave.propagate l hM w (↑↑a w) r -
              PhyslibElectromagnetism.Curved.SphericalWave.predicted l hM horizon w (↑↑a w)‖ ^
          2 ∂μ)
    (PhyslibElectromagnetism.Curved.SphericalWave.radialEnd M horizon) (nhds 0)
```

Hypotheses:

- `hM : 0 < M`
- `hb : 0 < b`
- `ha : ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ, b ≤ ↑w ∨ ↑↑a w = 0`
