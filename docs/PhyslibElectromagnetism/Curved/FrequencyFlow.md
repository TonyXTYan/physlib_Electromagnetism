# Frequency dependence of the radial evolution

Module `PhyslibElectromagnetism.Curved.FrequencyFlow`, source [`PhyslibElectromagnetism/Curved/FrequencyFlow.lean`](../../../PhyslibElectromagnetism/Curved/FrequencyFlow.lean).

In compactified radius z the oscillator phase is singular at both
ends. A uniform bound on the drift by the vanishing coupling restores
joint continuity. Compare an exact solution at a nearby frequency
with the fixed solution, using Grönwall on the whole interval. No
measurability hypothesis on the scattering matrix is required.

### `PhyslibElectromagnetism.Curved.SphericalWave.Frequency`

Positive angular frequencies in the real-frequency problem.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.Frequency : Set ℝ
```

Definition:

```lean
abbrev Frequency := Ioi (0 : ℝ)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval`

Compactified radial interval from the horizon to spatial infinity.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval : Set ℝ
```

Definition:

```lean
abbrev RadialInterval := Icc (0 : ℝ) 1
```

### `PhyslibElectromagnetism.Curved.SphericalWave.joint_generator`

Joint continuity in positive frequency and compactified radius,
evaluated along any fixed continuous comparison curve.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.joint_generator {M : ℝ} (l : ℕ) (hM : 0 < M)
  (q : C(↑PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval, ℝ × ℝ)) :
  Continuous fun p => PhyslibElectromagnetism.Curved.Interaction.generator l M (↑p.1) (↑p.2) (q p.2)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.continuous_trajectory`

Continuous dependence at every compactified radius, in particular
at infinity. This works for any representatives satisfying the original
trajectory equation.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.continuous_trajectory {M : ℝ} (l : ℕ) (hM : 0 < M)
  {x : ℝ × ℝ} {q : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency → ℝ → ℝ × ℝ}
  (hq :
    ∀ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency),
      PhyslibElectromagnetism.Curved.Interaction.trajectory l M (↑w) x (q w))
  {z : ℝ} (hz : z ∈ PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval) :
  Continuous fun w => q w z
```

Hypotheses:

- `hM : 0 < M`
- `hq : ∀ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency), PhyslibElectromagnetism.Curved.Interaction.trajectory l M (↑w) x (q w)`
- `hz : z ∈ PhyslibElectromagnetism.Curved.SphericalWave.RadialInterval`
