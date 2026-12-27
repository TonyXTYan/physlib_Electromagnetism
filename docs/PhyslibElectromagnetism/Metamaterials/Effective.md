# Spherical mixtures, passive rings and slab retrieval

Module `PhyslibElectromagnetism.Metamaterials.Effective`, source [`PhyslibElectromagnetism/Metamaterials/Effective.lean`](../../../PhyslibElectromagnetism/Metamaterials/Effective.lean).

Use relative parameters in the medium rest frame and exp(+iωt) phasors.
The quasistatic spherical dipole closures below use complex host h,
inclusion i and effective response x. The volume fraction f is physically
between zero and one. Only the denominator conditions enter the algebra.
The ring is a separate single-resonance approximation. None of these
assumptions identifies a local bulk medium from an arbitrary microstructure.

### `PhyslibElectromagnetism.Effective.maxwell_garnett`

The Maxwell–Garnett dipole balance has at most one admissible solution.
The candidate must also satisfy `x + 2*h ≠ 0`, which can fail when the
host parameter vanishes.

```lean
theorem PhyslibElectromagnetism.Effective.maxwell_garnett (h i x : ℂ) (f : ℝ) (hi : i + 2 * h ≠ 0)
  (hx : x + 2 * h ≠ 0) (hd : i + 2 * h - ↑f * (i - h) ≠ 0) :
  (x - h) / (x + 2 * h) = ↑f * ((i - h) / (i + 2 * h)) ↔
    x = h * (i + 2 * h + 2 * ↑f * (i - h)) / (i + 2 * h - ↑f * (i - h))
```

Hypotheses:

- `hi : i + 2 * h ≠ 0`
- `hx : x + 2 * h ≠ 0`
- `hd : i + 2 * h - ↑f * (i - h) ≠ 0`

### `PhyslibElectromagnetism.Effective.bruggeman`

For spheres embedded in the unknown effective medium, vanishing
mean polarisation is equivalent to the Bruggeman quadratic. Select
the physical root by additional passivity and continuity conditions.

```lean
theorem PhyslibElectromagnetism.Effective.bruggeman (h i x : ℂ) (f : ℝ) (hi : i + 2 * x ≠ 0)
  (hh : h + 2 * x ≠ 0) :
  (1 - ↑f) * ((h - x) / (h + 2 * x)) + ↑f * ((i - x) / (i + 2 * x)) = 0 ↔
    2 * x ^ 2 - ((2 - 3 * ↑f) * h + (3 * ↑f - 1) * i) * x - h * i = 0
```

Hypotheses:

- `hi : i + 2 * x ≠ 0`
- `hh : h + 2 * x ≠ 0`

### `PhyslibElectromagnetism.Effective.ring_passive`

For filling F ≥ 0 and nonnegative damping γ in Hz, a split-ring
Lorentz term has nonpositive imaginary part at positive frequency f in Hz.
Exclude the ideal lossless pole. The real detuning a is f₀² − f².

```lean
theorem PhyslibElectromagnetism.Effective.ring_passive (F γ f a : ℝ) (hF : 0 ≤ F) (hγ : 0 ≤ γ) (hf : 0 < f)
  (hp : a ^ 2 + (γ * f) ^ 2 ≠ 0) : (1 + ↑(F * f ^ 2) / (↑a + Complex.I * ↑(γ * f))).im ≤ 0
```

Hypotheses:

- `hF : 0 ≤ F`
- `hγ : 0 ≤ γ`
- `hf : 0 < f`
- `hp : a ^ 2 + (γ * f) ^ 2 ≠ 0`

### `PhyslibElectromagnetism.Effective.branch`

A slab of thickness d metres at free-space wavenumber k in rad/m has
identical complex propagation factors for every integer index shift
2πm/(kd). A single normal-incidence measurement cannot resolve this choice.

```lean
theorem PhyslibElectromagnetism.Effective.branch (n : ℂ) (k d : ℝ) (hk : 0 < k) (hd : 0 < d) (m : ℤ) :
  Complex.exp (-Complex.I * (n + ↑m * (2 * ↑Real.pi) / (↑k * ↑d)) * ↑k * ↑d) =
    Complex.exp (-Complex.I * n * ↑k * ↑d)
```

Hypotheses:

- `hk : 0 < k`
- `hd : 0 < d`
