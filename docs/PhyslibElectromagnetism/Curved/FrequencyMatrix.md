# Continuous scattering matrix on the positive frequency axis

Module `PhyslibElectromagnetism.Curved.FrequencyMatrix`, source [`PhyslibElectromagnetism/Curved/FrequencyMatrix.lean`](../../../PhyslibElectromagnetism/Curved/FrequencyMatrix.lean).

Build the same two horizon-normalised radial solutions at every
frequency. Both transfer columns are continuous by the comparison
estimate. The Wronskian prevents the denominator of the scattering
matrix from vanishing. Both variable-frequency port maps, forward
and inverse, are jointly continuous in frequency and data.

### `PhyslibElectromagnetism.Curved.SphericalWave.flow`

Compact radial solution for a fixed pair of initial coefficients.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.flow {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) (x : ℝ × ℝ) : ℝ → ℝ × ℝ
```

Definition:

```lean
def flow (w : Frequency) (x : ℝ × ℝ) :=
  Classical.choose (trajectory_exists hM l w x)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.flow_spec`

The normalisation and differential equation of the chosen flow.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.flow_spec {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) (x : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.trajectory l M (↑w) x
    (PhyslibElectromagnetism.Curved.SphericalWave.flow l hM w x)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.flow_continuous`

Evaluation of the transfer at any fixed compact radius is
continuous on the whole positive frequency axis.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.flow_continuous {M : ℝ} (l : ℕ) (hM : 0 < M)
  (x : ℝ × ℝ) {z : ℝ} (hz : z ∈ PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval) :
  Continuous fun w => PhyslibElectromagnetism.Curved.SphericalWave.flow l hM w x z
```

Hypotheses:

- `hM : 0 < M`
- `hz : z ∈ PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval`

### `PhyslibElectromagnetism.Curved.SphericalWave.frequencyFrame`

A transfer frame obtained by evolving the two canonical initial
data on the compact radial interval.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.frequencyFrame {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  PhyslibElectromagnetism.Curved.Interaction.Frame l M ↑w
```

Definition:

```lean
def frequencyFrame (w : Frequency) : Frame l M w :=
  let p := flow l hM w (1,0)
  let q := flow l hM w (0,1)
  let hp := flow_spec l hM w (1,0)
  let hq := flow_spec l hM w (0,1)
  ⟨mode M w 0 p, mode M w 0 q, p 1, q 1,
    hp.solves hM w.property 0, hq.solves hM w.property 0,
    hp.horizon hM w.property 0, hq.horizon hM w.property 0,
    hp.infinity hM w.property 0, hq.infinity hM w.property 0⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.fibre`

Scattering at a single frequency, normalised by the radial Wronskian.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.fibre {M : ℝ} (l : ℕ) (hM : 0 < M)
  (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports ≃ₗᵢ[ℂ]
    PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def fibre (w : Frequency) : Ports ≃ₗᵢ[ℂ] Ports :=
  block (frequencyFrame l hM w) hM
```

### `PhyslibElectromagnetism.Curved.SphericalWave.transfer_continuous`

Continuity of the two complex transfer coefficients.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.transfer_continuous {M : ℝ} (l : ℕ) (hM : 0 < M) :
  (Continuous fun w => (PhyslibElectromagnetism.Curved.SphericalWave.frequencyFrame l hM w).alpha) ∧
    Continuous fun w => (PhyslibElectromagnetism.Curved.SphericalWave.frequencyFrame l hM w).beta
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.fibre_continuous`

Joint continuity of the physical scattering operator.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.fibre_continuous {M : ℝ} (l : ℕ) (hM : 0 < M) :
  Continuous fun p => (PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM p.1) p.2
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.inverse_continuous`

Time reversal gives joint continuity of the inverse with the same
Wronskian normalisation.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.inverse_continuous {M : ℝ} (l : ℕ) (hM : 0 < M) :
  Continuous fun p => (PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM p.1).symm p.2
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.operator_fibre`

The continuous family and the channel operator built by the
discrete theory agree, independently of the choice of frame.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.operator_fibre {M : ℝ}
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M) :
  c.operator hM = PhyslibElectromagnetism.Curved.SphericalWave.fibre c.degree hM ⟨c.frequency, ⋯⟩
```

Hypotheses:

- `hM : 0 < M`
