# Coherence from incident field overlap

Module `PhyslibElectromagnetism.Optics.Coherence`, source [`PhyslibElectromagnetism/Optics/Coherence.lean`](../../../PhyslibElectromagnetism/Optics/Coherence.lean).

Use a complex inner product space of power-normalised fields. For example
two orthogonal polarisations give ℂ², while a time or spatial average
can be modelled by an L² inner product. Squared norms are in watts.
Use the real sum and difference convention after absorbing fixed phases.

### `PhyslibElectromagnetism.Interference.splitting`

Equal output amplitudes k for nonzero single-port illumination
and total power conservation force the half-power normalisation.

```lean
theorem PhyslibElectromagnetism.Interference.splitting.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (u : V) (k : ℂ) (hu : u ≠ 0)
  (energy : ‖k • u‖ ^ 2 + ‖k • u‖ ^ 2 = ‖u‖ ^ 2) : ‖k‖ ^ 2 = 1 / 2
```

Hypotheses:

- `hu : u ≠ 0`
- `energy : ‖k • u‖ ^ 2 + ‖k • u‖ ^ 2 = ‖u‖ ^ 2`

### `PhyslibElectromagnetism.Interference.contrast`

Normalised mutual coherence. Defined as zero on a dark arm.

```lean
def PhyslibElectromagnetism.Interference.contrast.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (u v : V) : ℝ
```

Definition:

```lean
def contrast (u v : V) := ‖⟪u,v⟫_ℂ‖/(‖u‖*‖v‖)
```

### `PhyslibElectromagnetism.Interference.contrast_bounds`

Cauchy–Schwarz supplies the coherence constraint used by the
scalar power model. It includes orthogonal and dark inputs.

```lean
theorem PhyslibElectromagnetism.Interference.contrast_bounds.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (u v : V) :
  0 ≤ PhyslibElectromagnetism.Interference.contrast u v ∧
    PhyslibElectromagnetism.Interference.contrast u v ≤ 1
```

### `PhyslibElectromagnetism.Interference.phase_overlap`

Adding a phase delay to the second input rotates the measured
overlap even when the vectors are not collinear.

```lean
theorem PhyslibElectromagnetism.Interference.phase_overlap.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (u v : V) («δ» : ℝ) :
  (inner ℂ u (Complex.exp (↑«δ» * Complex.I) • v)).re =
    PhyslibElectromagnetism.Interference.contrast u v * ‖u‖ * ‖v‖ *
      Real.cos («δ» + (inner ℂ u v).arg)
```

### `PhyslibElectromagnetism.Interference.from_fields`

Square-law detection of a balanced linear combiner yields both
scalar port formulas for arbitrary coherent mode vectors. No independent
visibility or phase fit is needed.

```lean
theorem PhyslibElectromagnetism.Interference.from_fields.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (u v : V) (k : ℂ) («δ» : ℝ) (hk : ‖k‖ ^ 2 = 1 / 2) :
  have φ := «δ» + (inner ℂ u v).arg;
  ‖k • (u + Complex.exp (↑«δ» * Complex.I) • v)‖ ^ 2 =
      PhyslibElectromagnetism.Interference.port ‖u‖ ‖v‖
        (PhyslibElectromagnetism.Interference.contrast u v) φ ∧
    ‖k • (u - Complex.exp (↑«δ» * Complex.I) • v)‖ ^ 2 =
      PhyslibElectromagnetism.Interference.port ‖u‖ ‖v‖
        (PhyslibElectromagnetism.Interference.contrast u v) (φ + Real.pi)
```

Hypotheses:

- `hk : ‖k‖ ^ 2 = 1 / 2`

### `PhyslibElectromagnetism.Interference.balanced_interface`

One concrete Maxwell realisation of the balanced combiner. Set
Y₁/Y₂ = m², m = 1 + √2, and scale first-side electric quadratures
by m so both powers have the same units. Given only tangential E,H
continuity, outgoing quadratures are k(a+b), k(a−b) and k² = 1/2.
Apply separately to real and imaginary parts at a lossless interface.

```lean
theorem PhyslibElectromagnetism.Interference.balanced_interface (m a b c d : ℝ) (hm : 0 < m)
  (hr : m ^ 2 = 2 * m + 1) (he : a / m + c / m = d + b)
  (hh : m ^ 2 * (a / m - c / m) = 1 * (d - b)) :
  have k := (m - 1) / 2;
  c = k * (a + b) ∧ d = k * (a - b) ∧ k ^ 2 = 1 / 2
```

Hypotheses:

- `hm : 0 < m`
- `hr : m ^ 2 = 2 * m + 1`
- `he : a / m + c / m = d + b`
- `hh : m ^ 2 * (a / m - c / m) = 1 * (d - b)`
