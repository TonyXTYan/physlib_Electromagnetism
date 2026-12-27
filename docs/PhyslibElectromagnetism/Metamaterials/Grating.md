# Normal power in a Fourier expansion of a lossless grating

Module `PhyslibElectromagnetism.Metamaterials.Grating`, source [`PhyslibElectromagnetism/Metamaterials/Grating.lean`](../../../PhyslibElectromagnetism/Metamaterials/Grating.lean).

Use exp(+iωt) and orthonormal lateral harmonics with the same Bloch
wavenumber. Distances z are in metres. F and G are the Fourier components
of (Eᵧ,−Z₀Hₓ) for TE or (Z₀Hᵧ,Eₓ) for TM, in V/m. The mean normal flux
averaged over a period is the sum of their real inner products divided by
2Z₀. A and B include k₀ and have units m⁻¹. In a lossless source-free
layer both are Hermitian, even for a laterally shifted pattern. Only
differentiability at the stated axial position is required.

### `PhyslibElectromagnetism.Grating.zero_work`

A Hermitian matrix does no real work when multiplied by −i.
The diagonal is real and the two cross terms cancel for each pair.

```lean
theorem PhyslibElectromagnetism.Grating.zero_work {n : ℕ} (A : Fin n → Fin n → ℂ)
  (h : ∀ (i j : Fin n), A j i = (starRingEnd ℂ) (A i j)) (f : Fin n → ℂ) :
  ∑ i, inner ℝ (f i) (-Complex.I * ∑ j, A i j * f j) = 0
```

Hypotheses:

- `h : ∀ (i j : Fin n), A j i = (starRingEnd ℂ) (A i j)`

### `PhyslibElectromagnetism.Grating.flux_rate`

The local derivative of period-averaged axial flux vanishes for
the coupled Fourier equations F′ = −i B G and G′ = −i A F.

```lean
theorem PhyslibElectromagnetism.Grating.flux_rate {n : ℕ} (A B : Fin n → Fin n → ℂ)
  (ha : ∀ (i j : Fin n), A j i = (starRingEnd ℂ) (A i j))
  (hb : ∀ (i j : Fin n), B j i = (starRingEnd ℂ) (B i j)) (F G : Fin n → ℝ → ℂ) (z : ℝ)
  (hf : ∀ (i : Fin n), HasDerivAt (F i) (-Complex.I * ∑ j, B i j * G j z) z)
  (hg : ∀ (i : Fin n), HasDerivAt (G i) (-Complex.I * ∑ j, A i j * F j z) z) :
  HasDerivAt (fun s => ∑ i, inner ℝ (F i s) (G i s)) 0 z
```

Hypotheses:

- `ha : ∀ (i j : Fin n), A j i = (starRingEnd ℂ) (A i j)`
- `hb : ∀ (i j : Fin n), B j i = (starRingEnd ℂ) (B i j)`
- `hf : ∀ (i : Fin n), HasDerivAt (F i) (-Complex.I * ∑ j, B i j * G j z) z`
- `hg : ∀ (i : Fin n), HasDerivAt (G i) (-Complex.I * ∑ j, A i j * F j z) z`

### `PhyslibElectromagnetism.Grating.order_flux`

An isolated outgoing harmonic of admittance Y contributes its
real admittance times the squared amplitude. Purely evanescent and
grazing outgoing orders carry zero real normal power.

```lean
theorem PhyslibElectromagnetism.Grating.order_flux (a Y : ℂ) : inner ℝ a (Y * a) = Y.re * Complex.normSq a
```
