# Power at a passive one-port

Module `PhyslibElectromagnetism.Transmission.Reflection`, source [`PhyslibElectromagnetism/Transmission/Reflection.lean`](../../../PhyslibElectromagnetism/Transmission/Reflection.lean).

For a single-frequency travelling wave on a lossless line, measure current
towards the load, use exp(+iωt) phasors and take a positive real reference
impedance z. Z is the finite complex load impedance, also in ohms. The
amplitude and power ratios are dimensionless. No distributed loss, active
source at the load or complex reference impedance is modelled.

### `PhyslibElectromagnetism.Transmission.reflection`

Reflected over incident voltage for finite load Z and real reference z.
The physical domain is z > 0 and Re Z ≥ 0.

```lean
def PhyslibElectromagnetism.Transmission.reflection (Z : ℂ) (z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def reflection (Z : ℂ) (z : ℝ) : ℂ := (Z - z) / (Z + z)
```

### `PhyslibElectromagnetism.Transmission.denominator_ne_zero`

A passive load and a positive reference cannot cancel in the denominator.

```lean
theorem PhyslibElectromagnetism.Transmission.denominator_ne_zero {Z : ℂ} {z : ℝ} (hZ : 0 ≤ Z.re)
  (hz : 0 < z) : Z + ↑z ≠ 0
```

Hypotheses:

- `hZ : 0 ≤ Z.re`
- `hz : 0 < z`

### `PhyslibElectromagnetism.Transmission.matched_iff`

With a positive real reference a passive load reflects no voltage exactly
when it is matched, including zero reactance.

```lean
theorem PhyslibElectromagnetism.Transmission.matched_iff {Z : ℂ} {z : ℝ} (hZ : 0 ≤ Z.re) (hz : 0 < z) :
  PhyslibElectromagnetism.Transmission.reflection Z z = 0 ↔ Z = ↑z
```

Hypotheses:

- `hZ : 0 ≤ Z.re`
- `hz : 0 < z`

### `PhyslibElectromagnetism.Transmission.accepted_power`

For a passive load on a line of positive real impedance, the fraction
of incident power accepted equals 4 z Re Z / |Z + z|².

```lean
theorem PhyslibElectromagnetism.Transmission.accepted_power {Z : ℂ} {z : ℝ} (hZ : 0 ≤ Z.re) (hz : 0 < z) :
  1 - ‖PhyslibElectromagnetism.Transmission.reflection Z z‖ ^ 2 = 4 * z * Z.re / ‖Z + ↑z‖ ^ 2
```

Hypotheses:

- `hZ : 0 ≤ Z.re`
- `hz : 0 < z`

### `PhyslibElectromagnetism.Transmission.passive_bound`

A finite passive load reflects at most the incident voltage magnitude.

```lean
theorem PhyslibElectromagnetism.Transmission.passive_bound {Z : ℂ} {z : ℝ} (hZ : 0 ≤ Z.re) (hz : 0 < z) :
  ‖PhyslibElectromagnetism.Transmission.reflection Z z‖ ≤ 1
```

Hypotheses:

- `hZ : 0 ≤ Z.re`
- `hz : 0 < z`

### `PhyslibElectromagnetism.Transmission.reactive`

For positive reference z, every finite purely reactive load (including
the short circuit) reflects all incident power.

```lean
theorem PhyslibElectromagnetism.Transmission.reactive {Z : ℂ} {z : ℝ} (hZ : Z.re = 0) (hz : 0 < z) :
  ‖PhyslibElectromagnetism.Transmission.reflection Z z‖ = 1
```

Hypotheses:

- `hZ : Z.re = 0`
- `hz : 0 < z`

### `PhyslibElectromagnetism.Transmission.vswr`

A positive load resistance and reference give a positive standing-wave
minimum and a finite voltage standing wave ratio. The second form uses
accepted power and avoids subtracting nearly equal amplitudes.

```lean
theorem PhyslibElectromagnetism.Transmission.vswr {Z : ℂ} {z : ℝ} (hZ : 0 < Z.re) (hz : 0 < z) :
  have g := ‖PhyslibElectromagnetism.Transmission.reflection Z z‖;
  0 < 1 - g ∧
    1 ≤ (1 + g) / (1 - g) ∧ (1 + g) / (1 - g) = (1 + g) ^ 2 / (4 * z * Z.re / ‖Z + ↑z‖ ^ 2)
```

Hypotheses:

- `hZ : 0 < Z.re`
- `hz : 0 < z`
