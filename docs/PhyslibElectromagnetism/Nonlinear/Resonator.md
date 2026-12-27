# Homogeneous solutions and sidebands in a driven Kerr ring

Module `PhyslibElectromagnetism.Nonlinear.Resonator`, source [`PhyslibElectromagnetism/Nonlinear/Resonator.lean`](../../../PhyslibElectromagnetism/Nonlinear/Resonator.lean).

Use the dimensionless Lugiato–Lefever equation in a rotating frame with
real pump F, detuning δ and unit amplitude decay and Kerr coefficient.
The dispersive term is i D ∂θθ A / 2 on the circle, with D positive for
anomalous dispersion. A homogeneous steady field x + i y satisfies
F = x − (δ − I)y and y = −(δ − I)x with intensity I = x² + y².

In quadratures aligned with that field, the amplitude and phase
perturbations of azimuthal mode m obey the linear system below with
d = δ + D m²/2. These results concern the homogeneous solution and
the onset of linear growth. They do not classify nonlinear attractors.

### `PhyslibElectromagnetism.Resonator.pumpPower`

Squared drive required at a given homogeneous intensity.

```lean
def PhyslibElectromagnetism.Resonator.pumpPower («δ» I : ℝ) : ℝ
```

Definition:

```lean
def pumpPower (δ I : ℝ) : ℝ := I * (1 + (δ - I) ^ 2)
```

### `PhyslibElectromagnetism.Resonator.steady_iff`

The cubic response is necessary and sufficient for a homogeneous
steady state at intensity I, including the zero-drive solution.

```lean
theorem PhyslibElectromagnetism.Resonator.steady_iff («δ» F I : ℝ) :
  (∃ x y, I = x ^ 2 + y ^ 2 ∧ F = x - («δ» - I) * y ∧ y = -(«δ» - I) * x) ↔
    PhyslibElectromagnetism.Resonator.pumpPower «δ» I = F ^ 2
```

### `PhyslibElectromagnetism.Resonator.gainSq`

Squared growth rate before unit damping in the mode with effective
detuning d. A negative value gives oscillatory decay.

```lean
def PhyslibElectromagnetism.Resonator.gainSq (d I : ℝ) : ℝ
```

Definition:

```lean
def gainSq (d I : ℝ) : ℝ := I^2 - (2*I - d)^2
```

### `PhyslibElectromagnetism.Resonator.growingMode`

A nonzero pair of mode quadratures growing at a positive real rate.

```lean
def PhyslibElectromagnetism.Resonator.growingMode (d I : ℝ) : Prop
```

Definition:

```lean
def growingMode (d I : ℝ) : Prop :=
  ∃ g x y : ℝ, 0 < g ∧ (x ≠ 0 ∨ y ≠ 0) ∧
    g*x = -x + (d - I)*y ∧ g*y = -y + (3*I - d)*x
```

### `PhyslibElectromagnetism.Resonator.growing_iff`

The linearised sideband equations admit a growing real eigenmode
exactly when the squared undamped gain exceeds one.

```lean
theorem PhyslibElectromagnetism.Resonator.growing_iff (d I : ℝ) :
  PhyslibElectromagnetism.Resonator.growingMode d I ↔
    1 < PhyslibElectromagnetism.Resonator.gainSq d I
```

### `PhyslibElectromagnetism.Resonator.homogeneous_growth_iff`

A homogeneous perturbation grows exactly on the descending branch
of the pump-power curve. Equality corresponds to a marginal mode.

```lean
theorem PhyslibElectromagnetism.Resonator.homogeneous_growth_iff («δ» I : ℝ) :
  PhyslibElectromagnetism.Resonator.growingMode «δ» I ↔
    deriv (PhyslibElectromagnetism.Resonator.pumpPower «δ») I < 0
```
