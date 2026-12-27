# Bloch propagation and waveguide cutoff

Module `PhyslibElectromagnetism.Models.Modes`, source [`PhyslibElectromagnetism/Models/Modes.lean`](../../../PhyslibElectromagnetism/Models/Modes.lean).

Assume a periodic lossless reciprocal single-channel stack with a real
unit-determinant two-by-two transfer block. Its real half trace D gives
the phase equation cos θ = D for a propagating Bloch mode including
band edges. θ is the phase in radians per cell. In the guide results,
ω is angular frequency in rad/s, v the homogeneous bulk speed in m/s,
and β and κ the axial and cutoff wavenumbers in rad/m.

### `PhyslibElectromagnetism.Modes.recurrence`

Each real field component under a unit-determinant transfer block
obeys the same second-order recurrence, with coefficient twice the half trace.

```lean
theorem PhyslibElectromagnetism.Modes.recurrence (a b c d x y : ℝ) (h : a * d - b * c = 1) :
  a * (a * x + b * y) + b * (c * x + d * y) = (a + d) * (a * x + b * y) - x ∧
    c * (a * x + b * y) + d * (c * x + d * y) = (a + d) * (c * x + d * y) - y
```

Hypotheses:

- `h : a * d - b * c = 1`

### `PhyslibElectromagnetism.Modes.real_phase`

The Bloch phase equation admits a real solution precisely in the
closed pass interval. This is a criterion on D, independent of frequency units.

```lean
theorem PhyslibElectromagnetism.Modes.real_phase (D : ℝ) : (∃ θ, Real.cos θ = D) ↔ -1 ≤ D ∧ D ≤ 1
```

### `PhyslibElectromagnetism.Modes.quarter_gap`

For two quarter-wave layers the half trace is −(a/b + b/a)/2.
Distinct positive normalised admittances a and b force a gap.

```lean
theorem PhyslibElectromagnetism.Modes.quarter_gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
  -(a / b + b / a) / 2 < -1
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hne : a ≠ b`

### `PhyslibElectromagnetism.Modes.above_cutoff`

A nonzero real axial wavenumber in a uniform guide obeying the
separated dispersion relation requires frequency above cutoff.

```lean
theorem PhyslibElectromagnetism.Modes.above_cutoff (ω v β κ : ℝ) (hf : 0 < ω) (hv : 0 < v) (hb : β ≠ 0)
  (h : ω ^ 2 = v ^ 2 * (κ ^ 2 + β ^ 2)) : v * κ < ω
```

Hypotheses:

- `hf : 0 < ω`
- `hv : 0 < v`
- `hb : β ≠ 0`
- `h : ω ^ 2 = v ^ 2 * (κ ^ 2 + β ^ 2)`
