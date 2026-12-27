# Finite spectra and wave propagation

Module `PhyslibElectromagnetism.Waves.Spectrum`, source [`PhyslibElectromagnetism/Waves/Spectrum.lean`](../../../PhyslibElectromagnetism/Waves/Spectrum.lean).

Take N > 0 equally spaced samples of a complex scalar envelope on a periodic
time or space interval. Use the unnormalised negative-exponent DFT and the
inverse with a factor 1/N. H is a dimensionless, diagonal transfer function.

For a power-normalised temporal amplitude in √W, the sum of squares times
the step in seconds is the sampled energy in J. A phase-only step preserves
that energy. For spatial electric field samples this sum alone is not a
normal Poynting flux. In particular the contraction hypothesis need not
hold for evanescent transmission or for an unnormalised interface field.

### `PhyslibElectromagnetism.Spectrum.propagate`

Propagate a periodic signal through the spectral multiplier H.

```lean
def PhyslibElectromagnetism.Spectrum.propagate {N : ℕ} [NeZero N] (H f : ZMod N → ℂ) : ZMod N → ℂ
```

Definition:

```lean
def propagate (H f : ZMod N → ℂ) : ZMod N → ℂ :=
  dft.symm (fun k => H k * dft f k)
```

### `PhyslibElectromagnetism.Spectrum.adjoint`

Adjoint identity for the unnormalised transform. Reversing the sample
index conjugates the kernel, independently of the envelope phase convention.

```lean
theorem PhyslibElectromagnetism.Spectrum.adjoint {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
  ∑ k, ZMod.dft f k * (starRingEnd ℂ) (g k) = ∑ j, f j * (starRingEnd ℂ) (ZMod.dft g (-j))
```

Hypotheses:

- `[NeZero N]`

### `PhyslibElectromagnetism.Spectrum.parseval`

Parseval's identity with counting measure and the DFT scale N.

```lean
theorem PhyslibElectromagnetism.Spectrum.parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
  ∑ k, ‖ZMod.dft f k‖ ^ 2 = ↑N * ∑ j, ‖f j‖ ^ 2
```

Hypotheses:

- `[NeZero N]`

### `PhyslibElectromagnetism.Spectrum.contraction`

A transfer of modulus at most one at every bin cannot increase the
sum of squared envelope magnitudes.

```lean
theorem PhyslibElectromagnetism.Spectrum.contraction {N : ℕ} [NeZero N] (H f : ZMod N → ℂ)
  (h : ∀ (k : ZMod N), ‖H k‖ ≤ 1) :
  ∑ j, ‖PhyslibElectromagnetism.Spectrum.propagate H f j‖ ^ 2 ≤ ∑ j, ‖f j‖ ^ 2
```

Hypotheses:

- `[NeZero N]`
- `h : ∀ (k : ZMod N), ‖H k‖ ≤ 1`

### `PhyslibElectromagnetism.Spectrum.phase_only`

Arbitrary phase-only transfer preserves the sampled envelope norm.

```lean
theorem PhyslibElectromagnetism.Spectrum.phase_only {N : ℕ} [NeZero N] (H f : ZMod N → ℂ)
  (h : ∀ (k : ZMod N), ‖H k‖ = 1) :
  ∑ j, ‖PhyslibElectromagnetism.Spectrum.propagate H f j‖ ^ 2 = ∑ j, ‖f j‖ ^ 2
```

Hypotheses:

- `[NeZero N]`
- `h : ∀ (k : ZMod N), ‖H k‖ = 1`
