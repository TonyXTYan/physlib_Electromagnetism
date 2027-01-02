# Airy reflection from a differential Maxwell boundary problem

Module `PhyslibElectromagnetism.Optics.MaxwellSlab`, source [`PhyslibElectromagnetism/Optics/MaxwellSlab.lean`](../../../PhyslibElectromagnetism/Optics/MaxwellSlab.lean).

Take transverse peak phasors Eₓ in V/m and Hᵧ in A/m with exp(−iωt).
A homogeneous lossless slab fills [0,L] in metres. The fields below are
smooth extensions of its interior traces, not differentiable across jumps
of material coefficients. No propagating-wave ansatz is imposed inside.

### `PhyslibElectromagnetism.MaxwellSlab.curls`

The two transverse source-free curl equations for a single frequency,
with constant absolute permittivity and permeability in SI.

```lean
def PhyslibElectromagnetism.MaxwellSlab.curls (E H : ℝ → ℂ) (ε μ ω L : ℝ) : Prop
```

Definition:

```lean
def curls (E H : ℝ → ℂ) (ε μ ω L : ℝ) : Prop :=
  ∀ z ∈ Icc 0 L, HasDerivAt E (I*ω*μ*H z) z ∧ HasDerivAt H (I*ω*ε*E z) z
```

### `PhyslibElectromagnetism.MaxwellSlab.transport`

A differentiable mode with constant complex logarithmic growth rate q
per metre propagates by the exponential multiplier, including zero field.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.transport (f : ℝ → ℂ) (q : ℂ) (L : ℝ) (hl : 0 ≤ L)
  (h : ∀ z ∈ Set.Icc 0 L, HasDerivAt f (q * f z) z) : f L = Complex.exp (q * ↑L) * f 0
```

Hypotheses:

- `hl : 0 ≤ L`
- `h : ∀ z ∈ Set.Icc 0 L, HasDerivAt f (q * f z) z`

### `PhyslibElectromagnetism.MaxwellSlab.propagate`

The curl equations force forward and backward transport of H ± YE.
Here Y² = ε/μ, with positive Y for the physical branch.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.propagate (E H : ℝ → ℂ) (ε μ ω L Y : ℝ) (hl : 0 ≤ L)
  (hy : μ * Y ^ 2 = ε) (h : PhyslibElectromagnetism.MaxwellSlab.curls E H ε μ ω L) :
  have p := Complex.exp (Complex.I * ↑ω * ↑μ * ↑Y * ↑L);
  H L + ↑Y * E L = p * (H 0 + ↑Y * E 0) ∧ H 0 - ↑Y * E 0 = p * (H L - ↑Y * E L)
```

Hypotheses:

- `hl : 0 ≤ L`
- `hy : μ * Y ^ 2 = ε`
- `h : PhyslibElectromagnetism.MaxwellSlab.curls E H ε μ ω L`

### `PhyslibElectromagnetism.MaxwellSlab.reflection`

Unit incident field from a medium of admittance y, the same medium
beyond the slab, no incoming light from the right, no sheet sources.
The four boundary values express tangential field continuity. The
reflection amplitude follows for every solution, including at resonance.
For y = Y, E = exp(iωμYz), H = YE is a matched solution.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.reflection (E H : ℝ → ℂ) (ε μ ω L y : ℝ) (he : 0 < ε)
  (hm : 0 < μ) (hl : 0 ≤ L) (hy : 0 < y) (h : PhyslibElectromagnetism.MaxwellSlab.curls E H ε μ ω L)
  (r t : ℂ) (e₀ : E 0 = 1 + r) (h₀ : H 0 = ↑y * (1 - r)) (eL : E L = t) (hL : H L = ↑y * t) :
  have Y := √(ε / μ);
  have a := ↑((y - Y) / (y + Y));
  have p := Complex.exp (Complex.I * ↑ω * ↑μ * ↑Y * ↑L);
  r = (a - a * p ^ 2) / (1 - a * a * p ^ 2)
```

Hypotheses:

- `he : 0 < ε`
- `hm : 0 < μ`
- `hl : 0 ≤ L`
- `hy : 0 < y`
- `h : PhyslibElectromagnetism.MaxwellSlab.curls E H ε μ ω L`
- `e₀ : E 0 = 1 + r`
- `h₀ : H 0 = ↑y * (1 - r)`
- `eL : E L = t`
- `hL : H L = ↑y * t`

### `PhyslibElectromagnetism.MaxwellSlab.accumulate`

Integral form of a transverse curl law, accumulated from the left face.

```lean
def PhyslibElectromagnetism.MaxwellSlab.accumulate (a q : ℂ) (f : ℝ → ℂ) (z : ℝ) : ℂ
```

Definition:

```lean
def accumulate (a q : ℂ) (f : ℝ → ℂ) (z : ℝ) := a + q*(∫ s in (0 : ℝ)..z, f s)
```

### `PhyslibElectromagnetism.MaxwellSlab.airy_from_integrals`

Integral Faraday and Ampère balances measured from the incident
medium to every section and through to the exit medium imply the Airy
reflected power. Only continuity of the interior profiles is needed
(extend them continuously off the interval). The two exterior media
share positive admittance y. The flux ratio thus equals |r|².

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.airy_from_integrals (E H : ℝ → ℂ) (ε μ ω L y : ℝ) (he : 0 < ε)
  (hm : 0 < μ) (hl : 0 ≤ L) (hy : 0 < y) (ce : Continuous E) (ch : Continuous H) (r t : ℂ)
  (faraday :
    ∀ z ∈ Set.Icc 0 L,
      E z = PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H z)
  (ampere :
    ∀ z ∈ Set.Icc 0 L,
      H z = PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε) E z)
  (exitE : t = PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H L)
  (exitH :
    ↑y * t =
      PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε) E L) :
  have Y := √(ε / μ);
  have a := (y - Y) / (y + Y);
  have p := Complex.exp (Complex.I * ↑ω * ↑μ * ↑Y * ↑L);
  Complex.normSq r =
    ((a - a) ^ 2 + 4 * (a * a) * ((1 - (p ^ 2).re) / 2)) /
      PhyslibElectromagnetism.Etalon.airy (a * a) ((1 - (p ^ 2).re) / 2)
```

Hypotheses:

- `he : 0 < ε`
- `hm : 0 < μ`
- `hl : 0 ≤ L`
- `hy : 0 < y`
- `ce : Continuous E`
- `ch : Continuous H`
- `faraday : ∀ z ∈ Set.Icc 0 L, E z = PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H z`
- `ampere : ∀ z ∈ Set.Icc 0 L, H z = PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε) E z`
- `exitE : t = PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H L`
- `exitH : ↑y * t = PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε) E L`

### `PhyslibElectromagnetism.MaxwellSlab.harmonic`

Complex notation for the two quadratures at angular frequency ω.
The real observable is the real part.

```lean
def PhyslibElectromagnetism.MaxwellSlab.harmonic (ω : ℝ) (a : ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
def harmonic (ω : ℝ) (a : ℂ) (t : ℝ) := a*exp (-I*ω*t)
```

### `PhyslibElectromagnetism.MaxwellSlab.loop`

For a transverse loop of unit width the integrated curl equation
says field difference equals minus the time derivative of enclosed
flux. With harmonic flux this forces the accumulated field. Use m = μ
for Faraday and m = ε for the signed Ampère equation.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.loop (ω m z : ℝ) (left right : ℂ) (f : ℝ → ℂ)
  (law :
    HasDerivAt (PhyslibElectromagnetism.MaxwellSlab.harmonic ω (↑m * ∫ (s : ℝ) in 0..z, f s))
      (left - right) 0) :
  right = PhyslibElectromagnetism.MaxwellSlab.accumulate left (Complex.I * ↑ω * ↑m) f z
```

Hypotheses:

- `law : HasDerivAt (PhyslibElectromagnetism.MaxwellSlab.harmonic ω (↑m * ∫ (s : ℝ) in 0..z, f s)) (left - right) 0`

### `PhyslibElectromagnetism.MaxwellSlab.dispersion`

A progressive transverse wave in a uniform medium has H = Y E
and a regressive one has H = −Y E, as follows from the curl pairs.
Here k is the signed wave number and the electric amplitude is nonzero.
No speed or impedance relation is assumed.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.dispersion (E H : ℂ) (k ω μ ε : ℝ) (he : E ≠ 0) (hw : 0 < ω)
  (hm : 0 < μ) (faraday : ↑k * E = ↑ω * ↑μ * H) (ampere : ↑k * H = ↑ω * ↑ε * E) :
  k ^ 2 = ω ^ 2 * μ * ε ∧ H = ↑(k / (ω * μ)) * E
```

Hypotheses:

- `he : E ≠ 0`
- `hw : 0 < ω`
- `hm : 0 < μ`
- `faraday : ↑k * E = ↑ω * ↑μ * H`
- `ampere : ↑k * H = ↑ω * ↑ε * E`

### `PhyslibElectromagnetism.MaxwellSlab.cycle_flux`

Cycle average of the real signed Poynting flux Eₓ Hᵧ of a running
wave with signed admittance y. The integral is in carrier phase.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.cycle_flux (y : ℝ) (a : ℂ) :
  (∫ (θ : ℝ) in 0..2 * Real.pi, y * (a.re * Real.cos θ + a.im * Real.sin θ) ^ 2) / (2 * Real.pi) =
    y * Complex.normSq a / 2
```

### `PhyslibElectromagnetism.MaxwellSlab.existence`

The integral boundary problem has a solution for every pair of
positive admittances. This construction uses two travelling waves.
The necessity proof above applies even to solutions given without
such a decomposition. The end traces use a unit incident wave.

```lean
theorem PhyslibElectromagnetism.MaxwellSlab.existence (ε μ ω L y : ℝ) (he : 0 < ε) (hm : 0 < μ)
  (hy : 0 < y) :
  ∃ E H r t,
    Continuous E ∧
      Continuous H ∧
        (∀ z ∈ Set.Icc 0 L,
            E z =
              PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H z) ∧
          (∀ z ∈ Set.Icc 0 L,
              H z =
                PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε)
                  E z) ∧
            t = PhyslibElectromagnetism.MaxwellSlab.accumulate (1 + r) (Complex.I * ↑ω * ↑μ) H L ∧
              ↑y * t =
                PhyslibElectromagnetism.MaxwellSlab.accumulate (↑y * (1 - r)) (Complex.I * ↑ω * ↑ε)
                  E L
```

Hypotheses:

- `he : 0 < ε`
- `hm : 0 < μ`
- `hy : 0 < y`
