# Recovering electromagnetic modes from compact trajectories

Module `PhyslibElectromagnetism.Curved.Reconstruction`, source [`PhyslibElectromagnetism/Curved/Reconstruction.lean`](../../../PhyslibElectromagnetism/Curved/Reconstruction.lean).

Use geometric units G = c = 1. On r > 2M the radial oscillator is
reconstructed from a real coefficient trajectory, and the two first-order
equations imply C² regularity and the real Maxwell radial equation. No
regular extension of the oscillatory radial profile across 2M is assumed.

### `PhyslibElectromagnetism.Curved.Interaction.compact_mem`

Every finite exterior radius maps to the open compact interval.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.compact_mem {M r : ℝ} (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.compact M r ∈ Set.Ioo 0 1
```

Hypotheses:

- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.exterior_compact`

Inversion of the compact coordinate on the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.exterior_compact {M r : ℝ} (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.exterior M
      (PhyslibElectromagnetism.Curved.Interaction.compact M r) =
    r
```

Hypotheses:

- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.compact_horizon`

The compact coordinate extends continuously to zero at the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.compact_horizon (M : ℝ) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Interaction.compact M)
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)
```

### `PhyslibElectromagnetism.Curved.Interaction.compact_infinity`

The other endpoint is spatial infinity.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.compact_infinity (M : ℝ) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Interaction.compact M) Filter.atTop (nhds 1)
```

### `PhyslibElectromagnetism.Curved.Interaction.phase_deriv`

The tortoise derivative dθ/dr = ω/f is singular only at the excluded
horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.phase_deriv {M ω r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Interaction.phase M ω)
    (ω / (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r) r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.derivative`

The derivative in ordinary radius after the Jacobian cancels
with the compact potential.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.derivative {l : ℕ} {M ω r : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hr : 2 * M < r) :
  HasDerivAt (fun s => q (PhyslibElectromagnetism.Curved.Interaction.compact M s))
    (PhyslibElectromagnetism.Curved.Interaction.drift
      (PhyslibElectromagnetism.Curved.Interaction.phase M ω r)
      (PhyslibElectromagnetism.Curved.Angular.eigen l / ω / r ^ 2)
      (q (PhyslibElectromagnetism.Curved.Interaction.compact M r)))
    r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.wave`

Real radial wave reconstructed from the compact coefficients.

```lean
def PhyslibElectromagnetism.Curved.Interaction.wave (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def wave (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) :=
  position (phase M ω r) (q (compact M r))
```

### `PhyslibElectromagnetism.Curved.Interaction.velocity`

Reconstructed tortoise momentum divided by frequency.

```lean
def PhyslibElectromagnetism.Curved.Interaction.velocity (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def velocity (M ω : ℝ) (q : ℝ → ℝ × ℝ) (r : ℝ) :=
  speed (phase M ω r) (q (compact M r))
```

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.system`

The first-order radial system, including the centrifugal term.
The two potential terms in the position derivative cancel.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.system {l : ℕ} {M ω r : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hr : 2 * M < r) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Interaction.wave M ω q)
      (ω / (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r *
        PhyslibElectromagnetism.Curved.Interaction.velocity M ω q r)
      r ∧
    HasDerivAt (PhyslibElectromagnetism.Curved.Interaction.velocity M ω q)
      ((PhyslibElectromagnetism.Curved.Angular.eigen l / ω / r ^ 2 -
          ω / (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r) *
        PhyslibElectromagnetism.Curved.Interaction.wave M ω q r)
      r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.smooth`

The first-order equations bootstrap to C² regularity at every
exterior point, without differentiating the endpoint generator.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.smooth {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q)
  (hM : 0 < M) :
  ContDiffOn ℝ 2 (PhyslibElectromagnetism.Curved.Interaction.wave M ω q) (Set.Ioi (2 * M))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.mode`

Reconstructed radial wave with a harmonic time factor. A time phase
of −π/2 gives the sine quadrature.

```lean
def PhyslibElectromagnetism.Curved.Interaction.mode (M ω «δ» : ℝ) (q : ℝ → ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.Scattering.Mode
```

Definition:

```lean
def mode (M ω δ : ℝ) (q : ℝ → ℝ × ℝ) : Mode where
  T t := Real.cos (ω*t + δ)
  R := wave M ω q
  time := by fun_prop
```

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.momentum`

The reconstructed momentum equals ω times the rotated second
component.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.momentum {l : ℕ} {M ω r : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  («δ» : ℝ) (hr : 2 * M < r) :
  (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q).momentum
      (GeneralRelativity.Metrics.Spherical.schwarzschild M) r =
    ω * PhyslibElectromagnetism.Curved.Interaction.velocity M ω q r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.solves`

A genuine solution of the spin-one radial ODE for each real
coefficient pair at the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.solves {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hw : 0 < ω) («δ» : ℝ) :
  PhyslibElectromagnetism.Curved.Multipole.solution l
    (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q) M ω
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hw : 0 < ω`
