# Two-sided Schwarzschild electromagnetic scattering matrix

Module `PhyslibElectromagnetism.Curved.ScatteringMatrix`, source [`PhyslibElectromagnetism/Curved/ScatteringMatrix.lean`](../../../PhyslibElectromagnetism/Curved/ScatteringMatrix.lean).

At positive real frequency with time dependence exp(−iωt), each rotating
pair represents amplitudes towards decreasing and increasing tortoise
radius. A real transfer matrix of determinant one induces a complex
scattering matrix. Both transmission coefficients coincide, and the
sum of the two output powers equals the sum of the input powers.
Units are G = c = 1 with the phase origin fixed in `Interaction.phase`.

### `PhyslibElectromagnetism.Curved.Interaction.inward`

Coefficient of exp(−iθ) for a complex wave with real and imaginary
rotating data x and y.

```lean
def PhyslibElectromagnetism.Curved.Interaction.inward (x y : ℝ × ℝ) : ℂ
```

Definition:

```lean
def inward (x y : ℝ × ℝ) : ℂ := ⟨(x.1-y.2)/2, (y.1+x.2)/2⟩
```

### `PhyslibElectromagnetism.Curved.Interaction.outward`

Coefficient of exp(+iθ) for the same wave.

```lean
def PhyslibElectromagnetism.Curved.Interaction.outward (x y : ℝ × ℝ) : ℂ
```

Definition:

```lean
def outward (x y : ℝ × ℝ) : ℂ := ⟨(x.1+y.2)/2, (y.1-x.2)/2⟩
```

### `PhyslibElectromagnetism.Curved.Interaction.realData`

Real quadrature data with amplitudes T inward and B outward.

```lean
def PhyslibElectromagnetism.Curved.Interaction.realData (T B : ℂ) : ℝ × ℝ
```

Definition:

```lean
def realData (T B : ℂ) : ℝ × ℝ := (T.re+B.re, T.im-B.im)
```

### `PhyslibElectromagnetism.Curved.Interaction.imagData`

Imaginary quadrature data with amplitudes T inward and B outward.

```lean
def PhyslibElectromagnetism.Curved.Interaction.imagData (T B : ℂ) : ℝ × ℝ
```

Definition:

```lean
def imagData (T B : ℂ) : ℝ × ℝ := (T.im+B.im, B.re-T.re)
```

### `PhyslibElectromagnetism.Curved.Interaction.amplitudes`

The conversion between opposite wave amplitudes and rotating
quadrature data is invertible.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.amplitudes (T B : ℂ) :
  PhyslibElectromagnetism.Curved.Interaction.inward
        (PhyslibElectromagnetism.Curved.Interaction.realData T B)
        (PhyslibElectromagnetism.Curved.Interaction.imagData T B) =
      T ∧
    PhyslibElectromagnetism.Curved.Interaction.outward
        (PhyslibElectromagnetism.Curved.Interaction.realData T B)
        (PhyslibElectromagnetism.Curved.Interaction.imagData T B) =
      B
```

### `PhyslibElectromagnetism.Curved.Interaction.quadratures`

Amplitudes determine both radial quadratures.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.quadratures (x y : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.realData
        (PhyslibElectromagnetism.Curved.Interaction.inward x y)
        (PhyslibElectromagnetism.Curved.Interaction.outward x y) =
      x ∧
    PhyslibElectromagnetism.Curved.Interaction.imagData
        (PhyslibElectromagnetism.Curved.Interaction.inward x y)
        (PhyslibElectromagnetism.Curved.Interaction.outward x y) =
      y
```

### `PhyslibElectromagnetism.Curved.Interaction.flux_identity`

The difference of the outward and inward powers is exactly the
normalised radial current.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.flux_identity (x y : ℝ × ℝ) :
  Complex.normSq (PhyslibElectromagnetism.Curved.Interaction.outward x y) -
      Complex.normSq (PhyslibElectromagnetism.Curved.Interaction.inward x y) =
    PhyslibElectromagnetism.Curved.Interaction.area x y
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.alpha`

Inward-to-inward coefficient of the horizon-to-infinity transfer.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.alpha {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) : ℂ
```

Definition:

```lean
def alpha : ℂ := ⟨(P.u.1+P.v.2)/2, (P.u.2-P.v.1)/2⟩
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.beta`

Outward-to-inward coefficient of the horizon-to-infinity transfer.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.beta {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) : ℂ
```

Definition:

```lean
def beta : ℂ := ⟨(P.u.1-P.v.2)/2, (P.u.2+P.v.1)/2⟩
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.transfer_waves`

The real transfer matrix acts on travelling waves by conjugate
complex coefficients.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.transfer_waves {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (x y : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.inward
        (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v x)
        (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v y) =
      P.alpha * PhyslibElectromagnetism.Curved.Interaction.inward x y +
        P.beta * PhyslibElectromagnetism.Curved.Interaction.outward x y ∧
    PhyslibElectromagnetism.Curved.Interaction.outward
        (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v x)
        (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v y) =
      (starRingEnd ℂ) P.beta * PhyslibElectromagnetism.Curved.Interaction.inward x y +
        (starRingEnd ℂ) P.alpha * PhyslibElectromagnetism.Curved.Interaction.outward x y
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.unitary_transfer`

The Wronskian gives the indefinite unitary identity.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.unitary_transfer {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) :
  Complex.normSq P.alpha - Complex.normSq P.beta = 1
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.alpha_ne`

The denominator of the scattering problem never vanishes at
positive real frequency.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.alpha_ne {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) : P.alpha ≠ 0
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.transmission`

Transmission is the same in either direction, in the chosen
normalisation.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.transmission {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) : ℂ
```

Definition:

```lean
def transmission : ℂ := 1 / P.alpha
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.horizonReflection`

Reflection back towards the future horizon.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.horizonReflection {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) : ℂ
```

Definition:

```lean
def horizonReflection : ℂ := -P.beta / P.alpha
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.infinityReflection`

Reflection back towards spatial infinity.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.infinityReflection {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) : ℂ
```

Definition:

```lean
def infinityReflection : ℂ := conj P.beta / P.alpha
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.toHorizon`

Inward amplitude at the horizon for incident amplitudes A from
infinity and B from the horizon.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.toHorizon {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (A B : ℂ) : ℂ
```

Definition:

```lean
def toHorizon (A B : ℂ) := P.transmission * A + P.horizonReflection * B
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.toInfinity`

Outward amplitude at infinity for the same incident waves.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.toInfinity {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (A B : ℂ) : ℂ
```

Definition:

```lean
def toInfinity (A B : ℂ) := P.infinityReflection * A + P.transmission * B
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.solve`

Solving the two-channel transfer equations for the two outgoing
amplitudes, with the same transmission for either input.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.solve {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) (A B T R : ℂ) :
  A = P.alpha * T + P.beta * B ∧ R = (starRingEnd ℂ) P.beta * T + (starRingEnd ℂ) P.alpha * B ↔
    T = P.toHorizon A B ∧ R = P.toInfinity A B
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.unitarity`

Conservation of total power, including interference between arbitrary
waves incident simultaneously from opposite ends.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.unitarity {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) (A B : ℂ) :
  Complex.normSq (P.toHorizon A B) + Complex.normSq (P.toInfinity A B) =
    Complex.normSq A + Complex.normSq B
```

Hypotheses:

- `hM : 0 < M`
