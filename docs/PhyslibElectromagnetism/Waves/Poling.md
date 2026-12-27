# Second-harmonic exchange and pump depletion

Module `PhyslibElectromagnetism.Waves.Poling`, source [`PhyslibElectromagnetism/Waves/Poling.lean`](../../../PhyslibElectromagnetism/Waves/Poling.lean).

Take forward collinear carriers exp(i(kz − ωt)). Let A = x + i y and
B = u + i v be envelopes normalised so their squared moduli are fractions
of incident intensity at ω and 2ω respectively. In a transparent uniform
transverse slice the nonlinear source terms are A′ = i conj(C A) B and
B′ = i C A². The coupling C = p + i q may include a signed domain
orientation and exp(−i Δk z), where Δk = k₂ − 2k₁. Coupling has units of
inverse length, with z measured in the corresponding length unit.

These local equations omit linear transport and absorption. The derivative
identity applies inside smooth domains. It does not require continuity of
the coupling across a domain wall.

### `PhyslibElectromagnetism.Poling.manley_rowe`

The lossless nonlinear source redistributes optical power between the
two waves. At any point with the stated four derivatives their sum of
squared moduli has zero derivative, for arbitrary coupling quadratures.

```lean
theorem PhyslibElectromagnetism.Poling.manley_rowe (x y u v : ℝ → ℝ) (p q z : ℝ)
  (hx : HasDerivAt x (y z * (p * u z + q * v z) - x z * (p * v z - q * u z)) z)
  (hy : HasDerivAt y (x z * (p * u z + q * v z) + y z * (p * v z - q * u z)) z)
  (hu : HasDerivAt u (-(p * (2 * x z * y z) + q * (x z ^ 2 - y z ^ 2))) z)
  (hv : HasDerivAt v (p * (x z ^ 2 - y z ^ 2) - q * (2 * x z * y z)) z) :
  HasDerivAt (fun t => x t ^ 2 + y t ^ 2 + u t ^ 2 + v t ^ 2) 0 z
```

Hypotheses:

- `hx : HasDerivAt x (y z * (p * u z + q * v z) - x z * (p * v z - q * u z)) z`
- `hy : HasDerivAt y (x z * (p * u z + q * v z) + y z * (p * v z - q * u z)) z`
- `hu : HasDerivAt u (-(p * (2 * x z * y z) + q * (x z ^ 2 - y z ^ 2))) z`
- `hv : HasDerivAt v (p * (x z ^ 2 - y z ^ 2) - q * (2 * x z * y z)) z`

### `PhyslibElectromagnetism.Poling.fundamental`

Real fundamental amplitude for real constant coupling g and no mismatch.

```lean
def PhyslibElectromagnetism.Poling.fundamental (g z : ℝ) : ℝ
```

Definition:

```lean
def fundamental (g z : ℝ) : ℝ := 1 / cosh (g*z)
```

### `PhyslibElectromagnetism.Poling.harmonic`

Imaginary harmonic amplitude for real constant coupling g and no mismatch.

```lean
def PhyslibElectromagnetism.Poling.harmonic (g z : ℝ) : ℝ
```

Definition:

```lean
def harmonic (g z : ℝ) : ℝ := sinh (g*z) / cosh (g*z)
```

### `PhyslibElectromagnetism.Poling.initial`

The phase-matched solution starts with unit fundamental and no harmonic.

```lean
theorem PhyslibElectromagnetism.Poling.initial (g : ℝ) :
  PhyslibElectromagnetism.Poling.fundamental g 0 = 1 ∧
    PhyslibElectromagnetism.Poling.harmonic g 0 = 0
```

### `PhyslibElectromagnetism.Poling.matched`

With no detuning or transport, the real fundamental and imaginary
harmonic solve the depleted coupled equations for any signed real g.

```lean
theorem PhyslibElectromagnetism.Poling.matched (g z : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Poling.fundamental g)
      (-g * PhyslibElectromagnetism.Poling.fundamental g z *
        PhyslibElectromagnetism.Poling.harmonic g z)
      z ∧
    HasDerivAt (PhyslibElectromagnetism.Poling.harmonic g)
      (g * PhyslibElectromagnetism.Poling.fundamental g z ^ 2) z
```

### `PhyslibElectromagnetism.Poling.depletion`

For the matched solution, the converted power fraction tanh²(gz)
is exactly the missing fundamental power.

```lean
theorem PhyslibElectromagnetism.Poling.depletion (g z : ℝ) :
  PhyslibElectromagnetism.Poling.harmonic g z ^ 2 = Real.tanh (g * z) ^ 2 ∧
    PhyslibElectromagnetism.Poling.fundamental g z ^ 2 +
        PhyslibElectromagnetism.Poling.harmonic g z ^ 2 =
      1
```
