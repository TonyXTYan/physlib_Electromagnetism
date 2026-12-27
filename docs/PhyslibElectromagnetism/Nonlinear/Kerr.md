# Self-phase, cross-phase and four-wave exchange

Module `PhyslibElectromagnetism.Nonlinear.Kerr`, source [`PhyslibElectromagnetism/Nonlinear/Kerr.lean`](../../../PhyslibElectromagnetism/Nonlinear/Kerr.lean).

Assume lossless scalar optical modes with carriers exp(i(kz − ωt)), complex
amplitudes in √W and forward distance z in m. Kerr phase coefficients are
real. In a mixing term, g includes the phase mismatch and has units
1/(W m). The carrier weights are positive frequency ratios to a common
reference. The algebra uses only their sum rule. No linear dispersion,
Raman response or coupling to other frequencies is included.

### `PhyslibElectromagnetism.Kerr.rotate`

Constant phase rate r in rad/m.

```lean
def PhyslibElectromagnetism.Kerr.rotate (A : ℂ) (r z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def rotate (A : ℂ) (r z : ℝ) := A * Complex.exp ((↑(r*z) : ℂ) * I)
```

### `PhyslibElectromagnetism.Kerr.amplitude`

The exact phase flow preserves amplitude for every real rate.

```lean
theorem PhyslibElectromagnetism.Kerr.amplitude (A : ℂ) (r z : ℝ) :
  ‖PhyslibElectromagnetism.Kerr.rotate A r z‖ = ‖A‖
```

### `PhyslibElectromagnetism.Kerr.spm_xpm`

Without coherent exchange, a copolarised neighbour of constant power P
contributes twice its power to the phase. Set P = 0 for self-phase alone.
The formula solves the nonlinear phase equation with initial field A.

```lean
theorem PhyslibElectromagnetism.Kerr.spm_xpm (A : ℂ) (γ P z : ℝ) :
  have r := γ * (‖A‖ ^ 2 + 2 * P);
  PhyslibElectromagnetism.Kerr.rotate A r 0 = A ∧
    HasDerivAt (PhyslibElectromagnetism.Kerr.rotate A r)
      (Complex.I * ↑(γ * (‖PhyslibElectromagnetism.Kerr.rotate A r z‖ ^ 2 + 2 * P)) *
        PhyslibElectromagnetism.Kerr.rotate A r z)
      z
```

### `PhyslibElectromagnetism.Kerr.manley_rowe`

At a smooth point where the coupled equations hold, one signed
exchange rate determines all four photon flux derivatives. Real phase
rates a,b,c,d may include arbitrary self- and cross-phase shifts. The
carrier sum rule gives zero derivative of total power.

```lean
theorem PhyslibElectromagnetism.Kerr.manley_rowe (A B C D : ℝ → ℂ) (z a b c d w x y v : ℝ) (g : ℂ)
  (hs : w + x = y + v)
  (ha : HasDerivAt A (Complex.I * (↑a * A z + ↑w * ((starRingEnd ℂ) (g * B z) * (C z * D z)))) z)
  (hb : HasDerivAt B (Complex.I * (↑b * B z + ↑x * ((starRingEnd ℂ) (g * A z) * (C z * D z)))) z)
  (hc : HasDerivAt C (Complex.I * (↑c * C z + ↑y * (g * A z * B z * (starRingEnd ℂ) (D z)))) z)
  (hd : HasDerivAt D (Complex.I * (↑d * D z + ↑v * (g * A z * B z * (starRingEnd ℂ) (C z)))) z) :
  have r := 2 * (g * A z * B z * (starRingEnd ℂ) (C z * D z)).im;
  HasDerivAt (fun t => ‖A t‖ ^ 2) (w * r) z ∧
    HasDerivAt (fun t => ‖B t‖ ^ 2) (x * r) z ∧
      HasDerivAt (fun t => ‖C t‖ ^ 2) (-y * r) z ∧
        HasDerivAt (fun t => ‖D t‖ ^ 2) (-v * r) z ∧
          HasDerivAt (fun t => ‖A t‖ ^ 2 + ‖B t‖ ^ 2 + ‖C t‖ ^ 2 + ‖D t‖ ^ 2) 0 z
```

Hypotheses:

- `hs : w + x = y + v`
- `ha : HasDerivAt A (Complex.I * (↑a * A z + ↑w * ((starRingEnd ℂ) (g * B z) * (C z * D z)))) z`
- `hb : HasDerivAt B (Complex.I * (↑b * B z + ↑x * ((starRingEnd ℂ) (g * A z) * (C z * D z)))) z`
- `hc : HasDerivAt C (Complex.I * (↑c * C z + ↑y * (g * A z * B z * (starRingEnd ℂ) (D z)))) z`
- `hd : HasDerivAt D (Complex.I * (↑d * D z + ↑v * (g * A z * B z * (starRingEnd ℂ) (C z)))) z`

### `PhyslibElectromagnetism.Kerr.degenerate_balance`

A degenerate pump supplies two photons per pair. With pump weight
one and signal weight w, the signal power change is −w/2 times the
pump power change. This holds also for a nonzero idler seed U.

```lean
theorem PhyslibElectromagnetism.Kerr.degenerate_balance (P S : ℝ → ℂ) (U g : ℂ) (z a b w : ℝ)
  (hp : HasDerivAt P (Complex.I * (↑a * P z + 2 * ((starRingEnd ℂ) (g * P z) * S z * U))) z)
  (hs : HasDerivAt S (Complex.I * (↑b * S z + ↑w * (g * P z ^ 2 * (starRingEnd ℂ) U))) z) :
  HasDerivAt (fun t => w * ‖P t‖ ^ 2 + 2 * ‖S t‖ ^ 2) 0 z
```

Hypotheses:

- `hp : HasDerivAt P (Complex.I * (↑a * P z + 2 * ((starRingEnd ℂ) (g * P z) * S z * U))) z`
- `hs : HasDerivAt S (Complex.I * (↑b * S z + ↑w * (g * P z ^ 2 * (starRingEnd ℂ) U))) z`
