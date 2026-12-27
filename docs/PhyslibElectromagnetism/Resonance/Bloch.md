# Free Bloch evolution and a spin echo

Module `PhyslibElectromagnetism.Resonance.Bloch`, source [`PhyslibElectromagnetism/Resonance/Bloch.lean`](../../../PhyslibElectromagnetism/Resonance/Bloch.lean).

Use right-handed rotating axes, normalised equilibrium magnetisation (0,0,1)
and the proton convention d**M**/dt = γ **M** × **B** before relaxation.
Positive angular detuning ω turns +x towards −y. With time in seconds, ω
is in rad/s and the constant rates r₁ = 1/T₁ and r₂ = 1/T₂ are in s⁻¹.
Zero rates are lossless limits. No drive acts during a free interval.

The derivative identities hold for all real rates. Interpreting the
exponentials as attenuation needs nonnegative rates and forward time.
Each packet has one static offset. The echo assumes an ideal instantaneous
x half-turn, with no diffusion, exchange or pulse imperfections.

### `PhyslibElectromagnetism.Bloch.mx`

Transverse x component after a free interval starting at (a,b).

```lean
def PhyslibElectromagnetism.Bloch.mx (a b ω r t : ℝ) : ℝ
```

Definition:

```lean
def mx (a b ω r t : ℝ) : ℝ :=
  exp (-r*t) * (a*cos (ω*t) + b*sin (ω*t))
```

### `PhyslibElectromagnetism.Bloch.my`

Transverse y component after a free interval starting at (a,b).

```lean
def PhyslibElectromagnetism.Bloch.my (a b ω r t : ℝ) : ℝ
```

Definition:

```lean
def my (a b ω r t : ℝ) : ℝ :=
  exp (-r*t) * (b*cos (ω*t) - a*sin (ω*t))
```

### `PhyslibElectromagnetism.Bloch.mz`

Longitudinal recovery from z towards unit equilibrium.

```lean
def PhyslibElectromagnetism.Bloch.mz (z r t : ℝ) : ℝ
```

Definition:

```lean
def mz (z r t : ℝ) : ℝ := 1 + (z-1) * exp (-r*t)
```

### `PhyslibElectromagnetism.Bloch.initial`

The free solution starts at the prescribed magnetisation.

```lean
theorem PhyslibElectromagnetism.Bloch.initial (a b z ω r₁ r₂ : ℝ) :
  PhyslibElectromagnetism.Bloch.mx a b ω r₂ 0 = a ∧
    PhyslibElectromagnetism.Bloch.my a b ω r₂ 0 = b ∧ PhyslibElectromagnetism.Bloch.mz z r₁ 0 = z
```

### `PhyslibElectromagnetism.Bloch.equations`

These smooth functions solve the three rotating-frame Bloch equations
for constant detuning and relaxation rates, without a transverse drive.

```lean
theorem PhyslibElectromagnetism.Bloch.equations (a b z ω r₁ r₂ t : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Bloch.mx a b ω r₂)
      (ω * PhyslibElectromagnetism.Bloch.my a b ω r₂ t -
        r₂ * PhyslibElectromagnetism.Bloch.mx a b ω r₂ t)
      t ∧
    HasDerivAt (PhyslibElectromagnetism.Bloch.my a b ω r₂)
        (-ω * PhyslibElectromagnetism.Bloch.mx a b ω r₂ t -
          r₂ * PhyslibElectromagnetism.Bloch.my a b ω r₂ t)
        t ∧
      HasDerivAt (PhyslibElectromagnetism.Bloch.mz z r₁)
        (r₁ * (1 - PhyslibElectromagnetism.Bloch.mz z r₁ t)) t
```

### `PhyslibElectromagnetism.Bloch.transverse_sq`

Squared transverse length is independent of detuning. With zero r
the precession preserves length exactly.

```lean
theorem PhyslibElectromagnetism.Bloch.transverse_sq (a b ω r t : ℝ) :
  PhyslibElectromagnetism.Bloch.mx a b ω r t ^ 2 + PhyslibElectromagnetism.Bloch.my a b ω r t ^ 2 =
    (a ^ 2 + b ^ 2) * Real.exp (-r * t) ^ 2
```

### `PhyslibElectromagnetism.Bloch.contraction`

Nonnegative relaxation and elapsed time cannot increase the transverse
length or the longitudinal distance from equilibrium.

```lean
theorem PhyslibElectromagnetism.Bloch.contraction (a b z ω r₁ r₂ t : ℝ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
  (ht : 0 ≤ t) :
  PhyslibElectromagnetism.Bloch.mx a b ω r₂ t ^ 2 +
        PhyslibElectromagnetism.Bloch.my a b ω r₂ t ^ 2 ≤
      a ^ 2 + b ^ 2 ∧
    |PhyslibElectromagnetism.Bloch.mz z r₁ t - 1| ≤ |z - 1|
```

Hypotheses:

- `h₁ : 0 ≤ r₁`
- `h₂ : 0 ≤ r₂`
- `ht : 0 ≤ t`

### `PhyslibElectromagnetism.Bloch.echo`

At the end of two equal intervals about an ideal x half-turn, the
transverse packet refocuses along +x for a positive initial x component.
Both intervals contribute to T₂ decay, even for nonzero static detuning.

```lean
theorem PhyslibElectromagnetism.Bloch.echo (a ω r τ : ℝ) :
  have x := PhyslibElectromagnetism.Bloch.mx a 0 ω r τ;
  have y := PhyslibElectromagnetism.Bloch.my a 0 ω r τ;
  PhyslibElectromagnetism.Bloch.mx x (-y) ω r τ = a * Real.exp (-r * (2 * τ)) ∧
    PhyslibElectromagnetism.Bloch.my x (-y) ω r τ = 0
```
