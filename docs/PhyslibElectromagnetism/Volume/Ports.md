# Travelling-wave ports and coherent passivity

Module `PhyslibElectromagnetism.Volume.Ports`, source [`PhyslibElectromagnetism/Volume/Ports.lean`](../../../PhyslibElectromagnetism/Volume/Ports.lean).

Use peak phasors exp(+iωt) in a lossless port. Resolve the tangential
electric field e and the matching component h of −Z₀ ẑ × H, both in V/m.
For a propagating channel Y > 0 is the positive real modal admittance
in units of the vacuum admittance. For the two-port criterion take
power-normalised waves and a symmetric reciprocal scattering matrix
with the same reference impedance on both sides.

### `PhyslibElectromagnetism.Ports.travelling_flux`

Up to the common factor 1/(2Z₀), normal Poynting flux equals the
forward power minus backward power. No interference term remains.

```lean
theorem PhyslibElectromagnetism.Ports.travelling_flux (a b : ℂ) (Y : ℝ) :
  have e := a + b;
  have h := ↑Y * (a - b);
  ((starRingEnd ℂ) e * h).re = Y * (Complex.normSq a - Complex.normSq b)
```

### `PhyslibElectromagnetism.Ports.passive_iff`

A symmetric reciprocal two-port is passive for every coherent
illumination exactly when neither the even nor the odd input is amplified.
A single one-sided power check does not imply both bounds.

```lean
theorem PhyslibElectromagnetism.Ports.passive_iff (r t : ℂ) :
  (∀ (a b : ℂ),
      Complex.normSq (r * a + t * b) + Complex.normSq (t * a + r * b) ≤
        Complex.normSq a + Complex.normSq b) ↔
    Complex.normSq (r + t) ≤ 1 ∧ Complex.normSq (r - t) ≤ 1
```

### `PhyslibElectromagnetism.Ports.reference_planes`

In a lossless reference section the reflection picks up the
round-trip phase and transmission the two one-way phases. Their
individual powers are invariant under moving the two port planes.

```lean
theorem PhyslibElectromagnetism.Ports.reference_planes (r t p q : ℂ) (hp : Complex.normSq p = 1)
  (hq : Complex.normSq q = 1) :
  Complex.normSq (p * p * r) = Complex.normSq r ∧ Complex.normSq (p * q * t) = Complex.normSq t
```

Hypotheses:

- `hp : Complex.normSq p = 1`
- `hq : Complex.normSq q = 1`
