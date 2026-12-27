# Extraordinary refraction and zero-index transmission

Module `PhyslibElectromagnetism.Metamaterials.Tensors`, source [`PhyslibElectromagnetism/Metamaterials/Tensors.lean`](../../../PhyslibElectromagnetism/Metamaterials/Tensors.lean).

Real, homogeneous relative parameters at one frequency, with no
loss or spatial dispersion. For exp(+iωt − ik·r) in the xz plane put
u = kₓ/k₀ and q = k_z/k₀. Scale the TM magnetic phasor to Z₀Hᵧ = 1 V/m
and write E = (p,0,−x) V/m. Then (x,0,p) is the Poynting vector in
units 1/(2 Z₀) W/m². No inference about energy density in a dispersive
negative-parameter material is needed. The uniaxial axis lies in the xz
plane. All angles are in radians.

### `PhyslibElectromagnetism.Tensors.rotated_det`

With direction cosines s and t, rotation preserves the determinant
of the xz block of the relative permittivity.

```lean
theorem PhyslibElectromagnetism.Tensors.rotated_det (a b s t : ℝ) (unit : s ^ 2 + t ^ 2 = 1) :
  (a * t ^ 2 + b * s ^ 2) * (a * s ^ 2 + b * t ^ 2) - ((b - a) * s * t) ^ 2 = a * b
```

Hypotheses:

- `unit : s ^ 2 + t ^ 2 = 1`

### `PhyslibElectromagnetism.Tensors.elimination`

Eliminating the longitudinal field from the plane-wave curl equations
gives a shifted two-component eigenproblem. A, B and C are respectively
the xx, zz and xz entries of the symmetric electric tensor.

```lean
theorem PhyslibElectromagnetism.Tensors.elimination (A B C u q p x μ : ℝ) (hB : B ≠ 0)
  (dx : A * p - C * x = q) (dz : B * x - C * p = u) (curl : q * p + u * x = μ) :
  q + C * u / B = (A * B - C ^ 2) / B * p ∧ (q + C * u / B) * p = μ - u ^ 2 / B
```

Hypotheses:

- `hB : B ≠ 0`
- `dx : A * p - C * x = q`
- `dz : B * x - C * p = u`
- `curl : q * p + u * x = μ`

### `PhyslibElectromagnetism.Tensors.hyperbolic`

With perpendicular response a > 0, axial response b < 0 and μ > 0
there is a real forward TM solution for every real tangential u.
The transverse energy flux is opposite to every nonzero u.

```lean
theorem PhyslibElectromagnetism.Tensors.hyperbolic (a b μ u : ℝ) (ha : 0 < a) (hb : b < 0) (hm : 0 < μ) :
  ∃ q, 0 < q / a ∧ q ^ 2 / a + u ^ 2 / b = μ ∧ (u ≠ 0 → u * (u / b) < 0)
```

Hypotheses:

- `ha : 0 < a`
- `hb : b < 0`
- `hm : 0 < μ`

### `PhyslibElectromagnetism.Tensors.slab_balance`

For a real lossless normal mode with q² = ε μ, the squared
transmission denominator exceeds the squared reflection numerator by
four. The formulation includes q = 0 without dividing by q. Here
K is vacuum wave number times slab thickness.

```lean
theorem PhyslibElectromagnetism.Tensors.slab_balance (ε μ q K : ℝ) (dispersion : q ^ 2 = ε * μ) :
  (2 * Real.cos (q * K)) ^ 2 + ((ε + μ) * K * Real.sinc (q * K)) ^ 2 =
    4 + ((ε - μ) * K * Real.sinc (q * K)) ^ 2
```

Hypotheses:

- `dispersion : q ^ 2 = ε * μ`

### `PhyslibElectromagnetism.Tensors.power`

Normal-incidence power transmission of the real lossless slab
between vacuum ports, expressed using its vacuum electrical length K.

```lean
def PhyslibElectromagnetism.Tensors.power (ε μ q K : ℝ) : ℝ
```

Definition:

```lean
def power (ε μ q K : ℝ) : ℝ :=
  4/(4 + ((ε-μ)*K*Real.sinc (q*K))^2)
```

### `PhyslibElectromagnetism.Tensors.zero_limit`

Along any real propagating path with ε and q tending to zero and μ
tending to m, the finite slab has a unique power limit. For an electric
zero alone (m = 1) reflection persists. For a double zero (m = 0)
transmission tends to one, independently of the impedance ratio.

```lean
theorem PhyslibElectromagnetism.Tensors.zero_limit (ε μ q : ℝ → ℝ) (m K : ℝ)
  (he : Filter.Tendsto ε (nhds 0) (nhds 0)) (hm : Filter.Tendsto μ (nhds 0) (nhds m))
  (hq : Filter.Tendsto q (nhds 0) (nhds 0)) :
  Filter.Tendsto (fun t => PhyslibElectromagnetism.Tensors.power (ε t) (μ t) (q t) K) (nhds 0)
    (nhds (4 / (4 + (m * K) ^ 2)))
```

Hypotheses:

- `he : Filter.Tendsto ε (nhds 0) (nhds 0)`
- `hm : Filter.Tendsto μ (nhds 0) (nhds m)`
- `hq : Filter.Tendsto q (nhds 0) (nhds 0)`
