# Passive two-mirror cavity

Module `PhyslibElectromagnetism.Optics.Etalon`, source [`PhyslibElectromagnetism/Optics/Etalon.lean`](../../../PhyslibElectromagnetism/Optics/Etalon.lean).

Normal incidence, power-normalised amplitudes, lossless mirrors with
nonnegative amplitude reflectivities a and b. The one-way *power*
survival p multiplies the returning field after two passes. For round-trip
phase φ relative to resonance, u = sin²(φ/2). Use exp(−iωt).

The paraxial ABCD section adapts QMKitChecks/Laser.lean at d059297c,
copyright (c) 2026 Tony Yan, MIT licence (LICENSE-QMKit). Ray height
is in metres and angle in radians. Positive radii face the cavity.
For instance L = 0.1 m, R₁ = 0.3 m and R₂ = 0.2 m give strict stability.

### `PhyslibElectromagnetism.Etalon.airy`

Squared modulus of the feedback denominator, g = a b p.

```lean
def PhyslibElectromagnetism.Etalon.airy (g u : ℝ) : ℝ
```

Definition:

```lean
def airy (g u : ℝ) := (1-g)^2 + 4*g*u
```

### `PhyslibElectromagnetism.Etalon.reflected`

Complex reflected field from a real input mirror and a returning
amplitude d = b p. For phasor x+i y on the unit circle, its squared
modulus is the Airy reflected fraction, with u = (1−x)/2.

```lean
theorem PhyslibElectromagnetism.Etalon.reflected (a d x y : ℝ) (unit : x ^ 2 + y ^ 2 = 1) :
  Complex.normSq ((↑a - ↑d * (↑x + ↑y * Complex.I)) / (1 - ↑a * ↑d * (↑x + ↑y * Complex.I))) =
    ((a - d) ^ 2 + 4 * (a * d) * ((1 - x) / 2)) /
      PhyslibElectromagnetism.Etalon.airy (a * d) ((1 - x) / 2)
```

Hypotheses:

- `unit : x ^ 2 + y ^ 2 = 1`

### `PhyslibElectromagnetism.Etalon.regular`

The feedback sum is nonsingular for 0 ≤ g < 1 and u ≥ 0.
For example take two half-amplitude mirrors and p = 1.

```lean
theorem PhyslibElectromagnetism.Etalon.regular (g u : ℝ) (hg : 0 ≤ g) (h : g < 1) (hu : 0 ≤ u) :
  0 < PhyslibElectromagnetism.Etalon.airy g u
```

Hypotheses:

- `hg : 0 ≤ g`
- `h : g < 1`
- `hu : 0 ≤ u`

### `PhyslibElectromagnetism.Etalon.balance`

Reflected, transmitted and dissipated fractions sum to one.
Absorption includes both the forward and reflected passes.

```lean
theorem PhyslibElectromagnetism.Etalon.balance (a b p u : ℝ)
  (h : 0 < PhyslibElectromagnetism.Etalon.airy (a * b * p) u) :
  ((a - b * p) ^ 2 + 4 * (a * b * p) * u) / PhyslibElectromagnetism.Etalon.airy (a * b * p) u +
        (1 - a ^ 2) * p * (1 - b ^ 2) / PhyslibElectromagnetism.Etalon.airy (a * b * p) u +
      (1 - a ^ 2) * (1 - p) * (1 + p * b ^ 2) / PhyslibElectromagnetism.Etalon.airy (a * b * p) u =
    1
```

Hypotheses:

- `h : 0 < PhyslibElectromagnetism.Etalon.airy (a * b * p) u`

### `PhyslibElectromagnetism.Etalon.critical`

On resonance, reflection vanishes precisely at critical coupling.

```lean
theorem PhyslibElectromagnetism.Etalon.critical (a b p : ℝ) (h : a * b * p < 1) :
  (a - b * p) ^ 2 / PhyslibElectromagnetism.Etalon.airy (a * b * p) 0 = 0 ↔ a = b * p
```

Hypotheses:

- `h : a * b * p < 1`

### `PhyslibElectromagnetism.Etalon.half_power`

With nonzero transmission numerator, this is the half-power
condition. A physical crossing requires u in [0,1].

```lean
theorem PhyslibElectromagnetism.Etalon.half_power (g u : ℝ) :
  PhyslibElectromagnetism.Etalon.airy g u = 2 * PhyslibElectromagnetism.Etalon.airy g 0 ↔
    4 * g * u = (1 - g) ^ 2
```

### `PhyslibElectromagnetism.Etalon.ring_down`

Power decay over one round trip of duration T seconds, when the
field retains a factor g and τ is the energy lifetime in seconds.

```lean
theorem PhyslibElectromagnetism.Etalon.ring_down (T τ g : ℝ) (hg : 0 < g) (ht : τ ≠ 0)
  (h : T = -2 * τ * Real.log g) : Real.exp (-T / τ) = g ^ 2
```

Hypotheses:

- `hg : 0 < g`
- `ht : τ ≠ 0`
- `h : T = -2 * τ * Real.log g`

### `PhyslibElectromagnetism.Etalon.free`

A length `l` that a ray goes, acting on its height and its angle.

```lean
def PhyslibElectromagnetism.Etalon.free (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
def free (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, l; 0, 1]
```

### `PhyslibElectromagnetism.Etalon.bounce`

A mirror of the radius `R`.

```lean
def PhyslibElectromagnetism.Etalon.bounce (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ
```

Definition:

```lean
noncomputable def bounce (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -2 / R, 1]
```

### `PhyslibElectromagnetism.Etalon.round_trip`

Once to and fro from any place `x` between the mirrors: half the trace is `2 g₁ g₂ − 1`, and the determinant is 1.

```lean
theorem PhyslibElectromagnetism.Etalon.round_trip {L R₁ R₂ : ℝ} (x : ℝ) (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) :
  (PhyslibElectromagnetism.Etalon.free x * PhyslibElectromagnetism.Etalon.bounce R₁ *
                PhyslibElectromagnetism.Etalon.free L *
              PhyslibElectromagnetism.Etalon.bounce R₂ *
            PhyslibElectromagnetism.Etalon.free (L - x)).trace /
        2 =
      2 * ((1 - L / R₁) * (1 - L / R₂)) - 1 ∧
    (PhyslibElectromagnetism.Etalon.free x * PhyslibElectromagnetism.Etalon.bounce R₁ *
              PhyslibElectromagnetism.Etalon.free L *
            PhyslibElectromagnetism.Etalon.bounce R₂ *
          PhyslibElectromagnetism.Etalon.free (L - x)).det =
      1
```

Hypotheses:

- `h1 : R₁ ≠ 0`
- `h2 : R₂ ≠ 0`

### `PhyslibElectromagnetism.Etalon.stable`

The two-mirror ray matrix has half trace 2g−1 with
g = (1−L/R₁)(1−L/R₂). Strict stability excludes the degenerate endpoints.

```lean
theorem PhyslibElectromagnetism.Etalon.stable (g : ℝ) : |2 * g - 1| < 1 ↔ 0 < g ∧ g < 1
```

### `PhyslibElectromagnetism.Etalon.beam_returns`

With `1/q = (D − A)/2B − i √(1 − m²)/|B|`, `m = (A + D)/2`, a beam comes back as it was. Its radius `w` is in the last part, which is `λ/πw²`: that is the formula of `cavityMode`.

```lean
theorem PhyslibElectromagnetism.Etalon.beam_returns {A B C D : ℝ} {k : ℂ} (hB : B ≠ 0)
  (hdet : A * D - B * C = 1) (hm : |(A + D) / 2| < 1)
  (hk : k = ↑((D - A) / (2 * B)) - ↑(√(1 - ((A + D) / 2) ^ 2) / |B|) * Complex.I) :
  k ≠ 0 ∧ ↑A + ↑B * k ≠ 0 ∧ (↑C + ↑D * k) / (↑A + ↑B * k) = k
```

Hypotheses:

- `hB : B ≠ 0`
- `hdet : A * D - B * C = 1`
- `hm : |(A + D) / 2| < 1`
- `hk : k = ↑((D - A) / (2 * B)) - ↑(√(1 - ((A + D) / 2) ^ 2) / |B|) * Complex.I`
