# Frequency conversion in matched resonator chains

Module `PhyslibElectromagnetism.Metamaterials.Modulation`, source [`PhyslibElectromagnetism/Metamaterials/Modulation.lean`](../../../PhyslibElectromagnetism/Metamaterials/Modulation.lean).

Take exp(+iωt) in the rest frame. For a finite set of positive frequency
channels the squared amplitudes count photon flux in units of incident
flux. The dimensionless Hermitian matrix H represents detuning plus a
prescribed real periodic resonance shift divided by the positive amplitude
linewidth. The external fraction η is between zero and one in passive
devices. Changing a photon frequency can exchange energy with the bias.

### `PhyslibElectromagnetism.Modulation.hermitian_drive`

The expectation of the Hermitian modulation matrix is real.

```lean
theorem PhyslibElectromagnetism.Modulation.hermitian_drive {n : ℕ} (H : Fin n → Fin n → ℂ) (z : Fin n → ℂ)
  (hh : ∀ (j k : Fin n), (starRingEnd ℂ) (H j k) = H k j) :
  (∑ j, (starRingEnd ℂ) (z j) * ∑ k, H j k * z k).im = 0
```

Hypotheses:

- `hh : ∀ (j k : Fin n), (starRingEnd ℂ) (H j k) = H k j`

### `PhyslibElectromagnetism.Modulation.photon_balance`

For incident x, scaled cavity field z and emitted y, all outgoing
photon flux plus the intrinsic loss equals the incident flux. H can
couple arbitrarily many channels. This includes the finite Floquet
matrix of a single sinusoidally tuned resonator.

```lean
theorem PhyslibElectromagnetism.Modulation.photon_balance {n : ℕ} (H : Fin n → Fin n → ℂ) (η : ℝ)
  (x y z : Fin n → ℂ) (hh : ∀ (j k : Fin n), (starRingEnd ℂ) (H j k) = H k j)
  (hx : ∀ (j : Fin n), x j = z j + Complex.I * ∑ k, H j k * z k)
  (hy : ∀ (j : Fin n), y j = x j - 2 * ↑η * z j) :
  ∑ j, (Complex.normSq (y j) + 4 * η * (1 - η) * Complex.normSq (z j)) = ∑ j, Complex.normSq (x j)
```

Hypotheses:

- `hh : ∀ (j k : Fin n), (starRingEnd ℂ) (H j k) = H k j`
- `hx : ∀ (j : Fin n), x j = z j + Complex.I * ∑ k, H j k * z k`
- `hy : ∀ (j : Fin n), y j = x j - 2 * ↑η * z j`

### `PhyslibElectromagnetism.Modulation.two_path_bias`

Direct amplitude a and a frequency-converted return path b acquire
opposite bias phases on reversing the direction. A directional power
difference requires a nonzero sine s and a quadrature between the paths.
For a physical phase, c and s are its cosine and sine.

```lean
theorem PhyslibElectromagnetism.Modulation.two_path_bias (a b : ℂ) (c s : ℝ) :
  Complex.normSq (a + b * (↑c + Complex.I * ↑s)) - Complex.normSq (a + b * (↑c - Complex.I * ↑s)) =
    4 * s * (a * (starRingEnd ℂ) b).im
```

### `PhyslibElectromagnetism.Modulation.kerr_three_branches`

In the stationary Kerr equation x(1+(d−sx)²)=1, x is stored energy
relative to the on-resonance value. For three linewidths of detuning
and equal peak shift, the two off-resonance roots satisfy a quadratic.

```lean
theorem PhyslibElectromagnetism.Modulation.kerr_three_branches (x : ℝ) :
  x * (1 + (3 - 3 * x) ^ 2) = 1 ↔ x = 1 ∨ 9 * x ^ 2 - 9 * x + 1 = 0
```
