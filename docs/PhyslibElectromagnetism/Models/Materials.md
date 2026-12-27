# Passive electric oscillators

Module `PhyslibElectromagnetism.Models.Materials`, source [`PhyslibElectromagnetism/Models/Materials.lean`](../../../PhyslibElectromagnetism/Models/Materials.lean).

A stationary isotropic medium has one polarisation coordinate P in C/m²
and polarisation current J = P′ in A/m² per oscillator. Write ω₀ in rad/s,
γ in s⁻¹ and κ = ε₀ times the positive oscillator strength in s⁻².
The constitutive law is J′ + γJ + ω₀² P = κ E in SI units.

For exp(+iωt) the Laplace variable is s = iω. The retarded underdamped
kernel below is the response per unit κ to a delta impulse, with zero
polarisation and unit current just afterwards. No assumption of finite
steady state at an undamped resonance is made.

### `PhyslibElectromagnetism.Materials.pole_location`

A root s = x + i y of s² + γs + ω₀² lies in the closed left half-plane
when γ ≥ 0. Equivalently, the complex frequency has nonnegative imaginary
part. Includes a Drude root at zero.

```lean
theorem PhyslibElectromagnetism.Materials.pole_location (x y γ ω₀ : ℝ) (hγ : 0 ≤ γ)
  (hr : x ^ 2 - y ^ 2 + γ * x + ω₀ ^ 2 = 0) (hi : (2 * x + γ) * y = 0) : x ≤ 0
```

Hypotheses:

- `hγ : 0 ≤ γ`
- `hr : x ^ 2 - y ^ 2 + γ * x + ω₀ ^ 2 = 0`
- `hi : (2 * x + γ) * y = 0`

### `PhyslibElectromagnetism.Materials.storage_rate`

The oscillator storage rate equals supplied power density minus
damping loss at any time satisfying the constitutive law with κ > 0.

```lean
theorem PhyslibElectromagnetism.Materials.storage_rate (P J : ℝ → ℝ) (t E γ ω₀ κ : ℝ) (hκ : 0 < κ)
  (hp : HasDerivAt P (J t) t) (hj : HasDerivAt J (κ * E - γ * J t - ω₀ ^ 2 * P t) t) :
  HasDerivAt (fun s => (J s ^ 2 + ω₀ ^ 2 * P s ^ 2) / (2 * κ)) (E * J t - γ * J t ^ 2 / κ) t
```

Hypotheses:

- `hκ : 0 < κ`
- `hp : HasDerivAt P (J t) t`
- `hj : HasDerivAt J (κ * E - γ * J t - ω₀ ^ 2 * P t) t`

### `PhyslibElectromagnetism.Materials.passive`

For nonnegative damping and positive coupling the storage rate
cannot exceed the electrical input power density.

```lean
theorem PhyslibElectromagnetism.Materials.passive (E J γ κ : ℝ) (hγ : 0 ≤ γ) (hκ : 0 < κ) :
  E * J - γ * J ^ 2 / κ ≤ E * J
```

Hypotheses:

- `hγ : 0 ≤ γ`
- `hκ : 0 < κ`

### `PhyslibElectromagnetism.Materials.response`

Positive-time branch of the impulse kernel. Here a = γ/2 and
b = √(ω₀² − a²) > 0. The causal continuation is zero for t < 0.

```lean
def PhyslibElectromagnetism.Materials.response (a b t : ℝ) : ℝ
```

Definition:

```lean
def response (a b t : ℝ) := exp (-a*t) * sin (b*t) / b
```

### `PhyslibElectromagnetism.Materials.current`

Right-hand branch of the polarisation current after an impulse.

```lean
def PhyslibElectromagnetism.Materials.current (a b t : ℝ) : ℝ
```

Definition:

```lean
def current (a b t : ℝ) := exp (-a*t) * (cos (b*t) - a * sin (b*t) / b)
```

### `PhyslibElectromagnetism.Materials.impulse_initial`

The smooth branch starts with zero displacement and unit velocity.

```lean
theorem PhyslibElectromagnetism.Materials.impulse_initial (a b : ℝ) :
  PhyslibElectromagnetism.Materials.response a b 0 = 0 ∧
    PhyslibElectromagnetism.Materials.current a b 0 = 1
```

### `PhyslibElectromagnetism.Materials.impulse_equation`

After an impulse the smooth branch solves the unforced equation
with damping 2a and squared resonance a²+b². For a passive underdamped
oscillator choose a ≥ 0 and b > 0.

```lean
theorem PhyslibElectromagnetism.Materials.impulse_equation (a b t : ℝ) (hb : 0 < b) :
  HasDerivAt (PhyslibElectromagnetism.Materials.response a b)
      (PhyslibElectromagnetism.Materials.current a b t) t ∧
    HasDerivAt (PhyslibElectromagnetism.Materials.current a b)
      (-(2 * a) * PhyslibElectromagnetism.Materials.current a b t -
        (a ^ 2 + b ^ 2) * PhyslibElectromagnetism.Materials.response a b t)
      t
```

Hypotheses:

- `hb : 0 < b`
