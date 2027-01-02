# Source-free stress transport in a rotating exterior

Module `PhyslibElectromagnetism.Curved.HelicalCurrent`, source [`PhyslibElectromagnetism/Curved/HelicalCurrent.lean`](../../../PhyslibElectromagnetism/Curved/HelicalCurrent.lean).

The stress obtained by summing the two quadratures is invariant in
v and ψ. Its stationary energy balance reduces to a two-dimensional
divergence equation in r and u. In particular the polar flux must
be included before integrating in latitude.

### `PhyslibElectromagnetism.Curved.Superradiance.current`

The two-quadrature stress density.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.current (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def current (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j : Idx) :=
  mixed (density M a Q F x) (F x) i j + mixed (density M a Q G x) (G x) i j
```

### `PhyslibElectromagnetism.Curved.Superradiance.Quadrature.conserved`

Each quadrature separately carries a conserved stationary
energy current. Geometry work cancels by symmetry of the inverse.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Quadrature.conserved {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} {ε : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Quadrature M a Q ω m ε F G x)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.divergence
      (fun y =>
        PhyslibElectromagnetism.Curved.mixed
          (PhyslibElectromagnetism.Curved.Superradiance.density M a Q F y) (F y))
      x (Sum.inl 0) =
    0
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Quadrature M a Q ω m ε F G x`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Superradiance.Helical.current_diff`

The averaged current is differentiable wherever the Maxwell
equations and phase laws hold in the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Helical.current_diff {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  DifferentiableAt ℝ (fun y => PhyslibElectromagnetism.Curved.Superradiance.current M a Q F G y i j)
    x
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Superradiance.Helical.current_phase`

Opposite phase derivatives of the two quadratures cancel in
each component of the averaged stress.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Helical.current_phase {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) {b : PhyslibElectromagnetism.Curved.Idx}
  (hr : b ≠ Sum.inr 0) (hu : b ≠ Sum.inr 1) {c d : ℝ} (he : c + d = 0)
  (df :
    ∀ (i k : PhyslibElectromagnetism.Curved.Idx),
      SpaceTime.deriv b (fun y => F y i k) x = c * G x i k)
  (dg :
    ∀ (i k : PhyslibElectromagnetism.Curved.Idx),
      SpaceTime.deriv b (fun y => G y i k) x = d * F x i k)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv b (fun y => PhyslibElectromagnetism.Curved.Superradiance.current M a Q F G y i j)
      x =
    0
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hr : b ≠ Sum.inr 0`
- `hu : b ≠ Sum.inr 1`
- `he : c + d = 0`
- `df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv b (fun y => F y i k) x = c * G x i k`
- `dg : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv b (fun y => G y i k) x = d * F x i k`

### `PhyslibElectromagnetism.Curved.Superradiance.Helical.transport`

Local two-dimensional conservation law for a helical Maxwell
mode, derived from the full four-dimensional stress divergence.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Helical.transport {M a Q ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  SpaceTime.deriv (Sum.inr 0)
        (fun y =>
          PhyslibElectromagnetism.Curved.Superradiance.current M a Q F G y (Sum.inr 0) (Sum.inl 0))
        x +
      SpaceTime.deriv (Sum.inr 1)
        (fun y =>
          PhyslibElectromagnetism.Curved.Superradiance.current M a Q F G y (Sum.inr 1) (Sum.inl 0))
        x =
    0
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G x`
- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
