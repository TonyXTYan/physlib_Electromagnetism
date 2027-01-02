# From a two-level dissipative generator to the class-B equations

Module `PhyslibElectromagnetism.Optics.Medium`, source [`PhyslibElectromagnetism/Optics/Medium.lean`](../../../PhyslibElectromagnetism/Optics/Medium.lean).

Work in the real resonant sector in a rotating frame. Excited level
first, D the population difference, P twice the real off-diagonal entry.
The other quadrature is zero. Physical states have D²+P² ≤ 1. The
generator identity is algebraic on the entire real plane. Time in seconds,
real dimensionless cavity envelope E, gE the Rabi rate, k the matter to
field coupling and l the amplitude leakage rate, all rates in s⁻¹.

### `PhyslibElectromagnetism.Laser.state`

Unit-trace two-level state on the resonant meridian.

```lean
def PhyslibElectromagnetism.Laser.state (D P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def state (D P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+D)/2, P/2; P/2, (1-D)/2]
```

### `PhyslibElectromagnetism.Laser.jump`

Lindblad dissipator for a real jump matrix. Transpose is adjoint
on this sector.

```lean
def PhyslibElectromagnetism.Laser.jump (J ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def jump (J ρ : Matrix (Fin 2) (Fin 2) ℝ) :=
  J*ρ*J.transpose - (1/2 : ℝ) • (J.transpose*J*ρ + ρ*J.transpose*J)
```

### `PhyslibElectromagnetism.Laser.generator`

Rotating-wave generator with pump u, decay d and pure dephasing h.
Use nonnegative rates. A = −iH/ℏ is real skew-symmetric on resonance.

```lean
def PhyslibElectromagnetism.Laser.generator (Ω u d h : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
  Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def generator (Ω u d h : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ) :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,-Ω/2; Ω/2,0]
  A*ρ - ρ*A + u • jump !![0,1;0,0] ρ + d • jump !![0,0;1,0] ρ +
    (h/2) • jump !![1,0;0,-1] ρ
```

### `PhyslibElectromagnetism.Laser.bloch`

Population recovery, stimulated depletion and transverse damping
follow by evaluating the matrix generator. The other entries follow
at once, showing closure and zero derivative of the trace.

```lean
theorem PhyslibElectromagnetism.Laser.bloch (Ω u d h D P : ℝ) :
  have dx := u - d - (u + d) * D - Ω * P;
  have dp := Ω * D - ((u + d) / 2 + h) * P;
  PhyslibElectromagnetism.Laser.generator Ω u d h (PhyslibElectromagnetism.Laser.state D P) =
    !![dx / 2, dp / 2; dp / 2, -dx / 2]
```

### `PhyslibElectromagnetism.Laser.reduction`

Exact correction to the two rate equations. The input is the
two-level master equation on the resonant sector and the scalar
cavity equation dE = k P − l E. Set A to the population lifetime,
B to inverse threshold inversion and J to the intensity scale. Then
x = B D, s = J E², r = A B (u−d). No polarisation derivative is dropped.
For example u = 3, d = 1, h = 0, g = k = 3, l = 1 are admissible.

```lean
theorem PhyslibElectromagnetism.Laser.reduction (u d h g k l E D P dE dD dP : ℝ) (ha : 0 < u + d)
  (hh : 0 ≤ h) (hl : 0 < l)
  (master :
    !![dD / 2, dP / 2; dP / 2, -dD / 2] =
      PhyslibElectromagnetism.Laser.generator (g * E) u d h
        (PhyslibElectromagnetism.Laser.state D P))
  (cavity : dE = k * P - l * E) :
  have Γ := (u + d) / 2 + h;
  have A := 1 / (u + d);
  have B := g * k / (Γ * l);
  have J := A * g ^ 2 / Γ;
  have x := B * D;
  have s := J * E ^ 2;
  have r := A * B * (u - d);
  A * B * dD = r - x - x * s + A * B * g * E * dP / Γ ∧
    J * E * dE / l = (x - 1) * s - J * E * k * dP / (l * Γ)
```

Hypotheses:

- `ha : 0 < u + d`
- `hh : 0 ≤ h`
- `hl : 0 < l`
- `master : !![dD / 2, dP / 2; dP / 2, -dD / 2] = PhyslibElectromagnetism.Laser.generator (g * E) u d h (PhyslibElectromagnetism.Laser.state D P)`
- `cavity : dE = k * P - l * E`

### `PhyslibElectromagnetism.Laser.intensity_derivative`

The field-to-intensity chain rule supplies the left side of the
photon equation after multiplication by the photon lifetime 1/(2l).

```lean
theorem PhyslibElectromagnetism.Laser.intensity_derivative (E : ℝ → ℝ) (t v J : ℝ) (he : HasDerivAt E v t) :
  HasDerivAt (fun z => J * E z ^ 2) (2 * J * E t * v) t
```

Hypotheses:

- `he : HasDerivAt E v t`

### `PhyslibElectromagnetism.Laser.stationary`

At a stationary point the full matrix equation selects the same
dark and bright branches as the reduced laser without assuming rapid
polarisation decay. Above threshold a dark solution still exists.

```lean
theorem PhyslibElectromagnetism.Laser.stationary (u d h g k l E D P : ℝ) (ha : 0 < u + d) (hh : 0 ≤ h)
  (hl : 0 < l)
  (master :
    PhyslibElectromagnetism.Laser.generator (g * E) u d h
        (PhyslibElectromagnetism.Laser.state D P) =
      0)
  (cavity : k * P - l * E = 0) :
  have Γ := (u + d) / 2 + h;
  have B := g * k / (Γ * l);
  have x := B * D;
  have s := 1 / (u + d) * g ^ 2 / Γ * E ^ 2;
  have r := 1 / (u + d) * B * (u - d);
  x = r ∧ s = 0 ∨ x = 1 ∧ s = r - 1
```

Hypotheses:

- `ha : 0 < u + d`
- `hh : 0 ≤ h`
- `hl : 0 < l`
- `master : PhyslibElectromagnetism.Laser.generator (g * E) u d h (PhyslibElectromagnetism.Laser.state D P) = 0`
- `cavity : k * P - l * E = 0`

### `PhyslibElectromagnetism.Laser.tracking`

Quantitative fast-polarisation estimate at T seconds. For drive
F = g E D with |F'| ≤ M, the omitted derivative dP = F − ΓP satisfies
an exponentially decaying initial term plus a tracking term at most
M/Γ. This bounds the residual in the equations, not the integrated
error in an entire laser trajectory. Constant drive allows M = 0.

```lean
theorem PhyslibElectromagnetism.Laser.tracking (P F dF : ℝ → ℝ) (Γ M T : ℝ) (hg : 0 < Γ) (ht : 0 ≤ T)
  (hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (F t - Γ * P t) t)
  (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (dF t) t) (hv : ∀ t ∈ Set.Icc 0 T, |dF t| ≤ M) :
  have r := fun t => F t - Γ * P t;
  |r T| ≤ M / Γ + (|r 0| - M / Γ) * Real.exp (-(Γ * T))
```

Hypotheses:

- `hg : 0 < Γ`
- `ht : 0 ≤ T`
- `hp : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (F t - Γ * P t) t`
- `hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt F (dF t) t`
- `hv : ∀ t ∈ Set.Icc 0 T, |dF t| ≤ M`

### `PhyslibElectromagnetism.Laser.physical`

The Bloch disk is invariant under any real time-dependent resonant
drive. For nonnegative Lindblad rates the integrating factor times the
determinant of the density matrix cannot decrease. Thus physical initial
data keep nonnegative populations and a positive semidefinite state.

```lean
theorem PhyslibElectromagnetism.Laser.physical (D P Ω : ℝ → ℝ) (u d h T : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d)
  (hh : 0 ≤ h) (ht : 0 ≤ T) (initial : D 0 ^ 2 + P 0 ^ 2 ≤ 1)
  (hD : ∀ t ∈ Set.Icc 0 T, HasDerivAt D (u - d - (u + d) * D t - Ω t * P t) t)
  (hP : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (Ω t * D t - ((u + d) / 2 + h) * P t) t) :
  D T ^ 2 + P T ^ 2 ≤ 1
```

Hypotheses:

- `hu : 0 ≤ u`
- `hd : 0 ≤ d`
- `hh : 0 ≤ h`
- `ht : 0 ≤ T`
- `initial : D 0 ^ 2 + P 0 ^ 2 ≤ 1`
- `hD : ∀ t ∈ Set.Icc 0 T, HasDerivAt D (u - d - (u + d) * D t - Ω t * P t) t`
- `hP : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (Ω t * D t - ((u + d) / 2 + h) * P t) t`

### `PhyslibElectromagnetism.Laser.bright_example`

A bright stationary state with physical populations. Rates are
u = 3, d = 1, h = 0, g = 2, k = 6, l = 1 and E = 2. Its normalised
pump and intensity are 3 and 2.

```lean
theorem PhyslibElectromagnetism.Laser.bright_example :
  PhyslibElectromagnetism.Laser.generator (2 * 2) 3 1 0
        (PhyslibElectromagnetism.Laser.state (1 / 6) (1 / 3)) =
      0 ∧
    6 * (1 / 3) - 1 * 2 = 0 ∧ (1 / 6) ^ 2 + (1 / 3) ^ 2 < 1
```
