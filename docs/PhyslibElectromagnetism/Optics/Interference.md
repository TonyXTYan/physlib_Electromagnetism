# Two-path interference

Module `PhyslibElectromagnetism.Optics.Interference`, source [`PhyslibElectromagnetism/Optics/Interference.lean`](../../../PhyslibElectromagnetism/Optics/Interference.lean).

Take nonnegative field magnitudes a,b in √W immediately before an ideal
balanced combiner. Its static phases are included in φ, in radians.
The degree of coherence has magnitude v between zero and one.

### `PhyslibElectromagnetism.Interference.port`

Bright-port power in watts. Negating the cosine gives the other port.

```lean
def PhyslibElectromagnetism.Interference.port (a b v φ : ℝ) : ℝ
```

Definition:

```lean
def port (a b v φ : ℝ) := (a^2+b^2)/2 + v*a*b*Real.cos φ
```

### `PhyslibElectromagnetism.Interference.floor_bound`

A port cannot go below the mismatch floor plus the incoherent
contribution. Equality holds at destructive interference.

```lean
theorem PhyslibElectromagnetism.Interference.floor_bound (a b v φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hv : 0 ≤ v) :
  (a - b) ^ 2 / 2 + (1 - v) * a * b ≤ PhyslibElectromagnetism.Interference.port a b v φ
```

Hypotheses:

- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hv : 0 ≤ v`

### `PhyslibElectromagnetism.Interference.balanced`

Complementary ports conserve power and give the balanced beat signal.

```lean
theorem PhyslibElectromagnetism.Interference.balanced (a b v φ : ℝ) :
  PhyslibElectromagnetism.Interference.port a b v φ +
        PhyslibElectromagnetism.Interference.port a b v (φ + Real.pi) =
      a ^ 2 + b ^ 2 ∧
    PhyslibElectromagnetism.Interference.port a b v φ -
        PhyslibElectromagnetism.Interference.port a b v (φ + Real.pi) =
      2 * v * a * b * Real.cos φ
```

### `PhyslibElectromagnetism.Interference.visibility`

Fringe contrast for nonzero total light, for instance a = b = 1.

```lean
theorem PhyslibElectromagnetism.Interference.visibility (a b v : ℝ) (h : 0 < a ^ 2 + b ^ 2) (hv : 0 ≤ v) :
  (PhyslibElectromagnetism.Interference.port a b v 0 -
          PhyslibElectromagnetism.Interference.port a b v Real.pi) /
        (PhyslibElectromagnetism.Interference.port a b v 0 +
          PhyslibElectromagnetism.Interference.port a b v Real.pi) =
      2 * v * a * b / (a ^ 2 + b ^ 2) ∧
    2 * v * a * b / (a ^ 2 + b ^ 2) ≤ v
```

Hypotheses:

- `h : 0 < a ^ 2 + b ^ 2`
- `hv : 0 ≤ v`

### `PhyslibElectromagnetism.Interference.michelson`

Moving one Michelson mirror in vacuum by λ/4 interchanges outputs.
Lengths are in metres, positive travel lengthens the first arm.

```lean
theorem PhyslibElectromagnetism.Interference.michelson (a b v x lam : ℝ) (hl : 0 < lam) :
  PhyslibElectromagnetism.Interference.port a b v (4 * Real.pi * (x + lam / 4) / lam) =
    PhyslibElectromagnetism.Interference.port a b v (4 * Real.pi * x / lam + Real.pi)
```

Hypotheses:

- `hl : 0 < lam`

### `PhyslibElectromagnetism.Interference.beat`

The endpoint difference of the sine primitive for a rectangular
heterodyne exposure of half-width h, with beat angular frequency ω.

```lean
theorem PhyslibElectromagnetism.Interference.beat (φ ω h : ℝ) :
  Real.sin (φ + ω * h) - Real.sin (φ - ω * h) = 2 * Real.cos φ * Real.sin (ω * h)
```

### `PhyslibElectromagnetism.Interference.rectangular`

Rectangular average in beat phase, for nonzero half-span x.
For a receiver gate of duration T seconds take x = π Δν T.

```lean
theorem PhyslibElectromagnetism.Interference.rectangular (φ x : ℝ) (hx : x ≠ 0) :
  (∫ (t : ℝ) in φ - x..φ + x, Real.cos t) / (2 * x) = Real.cos φ * (Real.sin x / x)
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibElectromagnetism.Interference.sagnac`

Circular vacuum Sagnac loop in laboratory time. For circumference
2πR and signed rim speed RΩ with |RΩ| < c, multiply the travel-time
difference by c and remove the quadratic speed correction. This gives
the first-order path used for projected area πR². The rest case Ω = 0
is admissible. No moving medium or detector clock conversion is assumed.

```lean
theorem PhyslibElectromagnetism.Interference.sagnac (R Ω c : ℝ) (hc : 0 < c) (hv : |R * Ω| < c) :
  c * (2 * Real.pi * R / (c - R * Ω) - 2 * Real.pi * R / (c + R * Ω)) * (1 - (R * Ω / c) ^ 2) =
    4 * (Real.pi * R ^ 2) * Ω / c
```

Hypotheses:

- `hc : 0 < c`
- `hv : |R * Ω| < c`
