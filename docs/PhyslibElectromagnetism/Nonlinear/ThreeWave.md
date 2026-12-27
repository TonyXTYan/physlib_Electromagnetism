# Three-wave power exchange and singly resonant threshold

Module `PhyslibElectromagnetism.Nonlinear.ThreeWave`, source [`PhyslibElectromagnetism/Nonlinear/ThreeWave.lean`](../../../PhyslibElectromagnetism/Nonlinear/ThreeWave.lean).

Assume collinear forward carriers exp(i(kz − ωt)) in a transparent medium,
z in metres and complex envelopes in √W. The lower modes A,B have frequency
fractions w and 1−w of the sum mode C. For physical positive frequencies
0 < w < 1. The local complex coupling g in 1/(m √W) may include mismatch
and a signed nonlinear domain. Only the derivatives at a smooth point are
needed. These identities omit diffraction, linear losses and group delay.

### `PhyslibElectromagnetism.ThreeWave.power_rate`

A real phase rate a in rad/m drops out of d|A|²/dz. The remaining
complex drive S is in √W/m and w is its dimensionless frequency weight.

```lean
theorem PhyslibElectromagnetism.ThreeWave.power_rate (A : ℝ → ℂ) (z w a : ℝ) (S : ℂ)
  (h : HasDerivAt A (Complex.I * (↑a * A z + ↑w * S)) z) :
  HasDerivAt (fun t => ‖A t‖ ^ 2) (-2 * w * (S * (starRingEnd ℂ) (A z)).im) z
```

Hypotheses:

- `h : HasDerivAt A (Complex.I * (↑a * A z + ↑w * S)) z`

### `PhyslibElectromagnetism.ThreeWave.manley_rowe`

The two independent Manley–Rowe combinations and total power have
zero derivative under the depleted three-wave envelope equations. Division
by the corresponding lower carrier photon energy gives photon flux sums.

```lean
theorem PhyslibElectromagnetism.ThreeWave.manley_rowe (A B C : ℝ → ℂ) (z w : ℝ) (g : ℂ)
  (ha : HasDerivAt A (Complex.I * (↑w * ((starRingEnd ℂ) (g * B z) * C z))) z)
  (hb : HasDerivAt B (Complex.I * (↑(1 - w) * ((starRingEnd ℂ) (g * A z) * C z))) z)
  (hc : HasDerivAt C (Complex.I * (g * A z * B z)) z) :
  HasDerivAt (fun t => ‖A t‖ ^ 2 + w * ‖C t‖ ^ 2) 0 z ∧
    HasDerivAt (fun t => ‖B t‖ ^ 2 + (1 - w) * ‖C t‖ ^ 2) 0 z ∧
      HasDerivAt (fun t => ‖A t‖ ^ 2 + ‖B t‖ ^ 2 + ‖C t‖ ^ 2) 0 z
```

Hypotheses:

- `ha : HasDerivAt A (Complex.I * (↑w * ((starRingEnd ℂ) (g * B z) * C z))) z`
- `hb : HasDerivAt B (Complex.I * (↑(1 - w) * ((starRingEnd ℂ) (g * A z) * C z))) z`
- `hc : HasDerivAt C (Complex.I * (g * A z * B z)) z`

### `PhyslibElectromagnetism.ThreeWave.amplifier`

In a matched undepleted pump with constant real gain rate g in m⁻¹,
the real signal and rescaled imaginary idler start at (1,0) and solve
the linearised amplifier equations. Signal power gain is cosh²(gz).

```lean
theorem PhyslibElectromagnetism.ThreeWave.amplifier (g z : ℝ) :
  Real.cosh (g * 0) = 1 ∧
    Real.sinh (g * 0) = 0 ∧
      HasDerivAt (fun t => Real.cosh (g * t)) (g * Real.sinh (g * z)) z ∧
        HasDerivAt (fun t => Real.sinh (g * t)) (g * Real.cosh (g * z)) z
```

### `PhyslibElectromagnetism.ThreeWave.threshold`

Integrated matched gain at oscillation threshold. The ring returns
fraction R of signal power per pass. The idler is discarded each time.

```lean
def PhyslibElectromagnetism.ThreeWave.threshold (R : ℝ) : ℝ
```

Definition:

```lean
noncomputable def threshold (R : ℝ) : ℝ := arsinh √((1-R)/R)
```

### `PhyslibElectromagnetism.ThreeWave.threshold_unity`

With 0 < R < 1 the matched small-signal round-trip power gain at
threshold is exactly one. No finite-amplitude steady state is assumed.

```lean
theorem PhyslibElectromagnetism.ThreeWave.threshold_unity (R : ℝ) (hr : 0 < R) (hl : R < 1) :
  R * Real.cosh (PhyslibElectromagnetism.ThreeWave.threshold R) ^ 2 = 1
```

Hypotheses:

- `hr : 0 < R`
- `hl : R < 1`

### `PhyslibElectromagnetism.ThreeWave.grows`

With partial feedback the small-signal branch grows precisely when
the magnitude of the integrated gain exceeds the threshold.

```lean
theorem PhyslibElectromagnetism.ThreeWave.grows (R x : ℝ) (hr : 0 < R) (hl : R < 1) :
  1 < R * Real.cosh x ^ 2 ↔ PhyslibElectromagnetism.ThreeWave.threshold R < |x|
```

Hypotheses:

- `hr : 0 < R`
- `hl : R < 1`
