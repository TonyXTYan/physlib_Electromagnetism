# Overlap and null generators of the advanced Kerr–Newman chart

Module `PhyslibElectromagnetism.Curved.Overlap`, source [`PhyslibElectromagnetism/Curved/Overlap.lean`](../../../PhyslibElectromagnetism/Curved/Overlap.lean).

Pull back the metric, A and dA along the advanced coframe on the
Boyer–Lindquist domain. Only A acquires a radial term. The vector
∂ᵥ + Ω ∂ψ is normal and null on each regular root of Δ. Both Ω and
the electric potential of the generator are independent of latitude.

### `PhyslibElectromagnetism.Curved.Ingoing.coframe`

Jacobian of dv = dt + (r²+a²)dr/Δ, dψ = dφ + a dr/Δ.
Only r and u enter the metric and potential, and neither changes.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.coframe (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def coframe (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  if i = j then 1 else if j = R₁ then
    if i = V₀ then (x R₁ ^ 2 + a^2) / delta M a Q (x R₁)
    else if i = P₃ then a / delta M a Q (x R₁) else 0
  else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.pull`

Pull back a covariant pair of indices by the coordinate Jacobian.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.pull (J T : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def pull (J T : Tensor) (i j : Idx) : ℝ :=
  ∑ k, ∑ l, J k i * J l j * T k l
```

### `PhyslibElectromagnetism.Curved.Ingoing.overlap_metric`

The advanced metric pulls back to the Boyer–Lindquist metric wherever
both charts are regular.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.overlap_metric {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (PhyslibElectromagnetism.Curved.Ingoing.coframe M a Q x)
      (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x) =
    PhyslibElectromagnetism.Curved.Rotating.metric M a Q x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Ingoing.overlap_potential`

Pullback of the advanced potential differs by −Qr dr/Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.overlap_potential {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i,
      PhyslibElectromagnetism.Curved.Ingoing.coframe M a Q x i j *
        PhyslibElectromagnetism.Curved.Rotating.potential a Q x i =
    PhyslibElectromagnetism.Curved.Rotating.potential a Q x j -
      if j = Sum.inr 0 then
        Q * x.val 3 (Sum.inr 0) /
          PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0))
      else 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Ingoing.overlap_field`

The two-form itself agrees on the overlap, including radial entries.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.overlap_field {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.Ingoing.pull
      (PhyslibElectromagnetism.Curved.Ingoing.coframe M a Q x)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q)
        x) =
    PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Ingoing.omega`

The angular velocity of the normalised generator at radius r.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.omega (a r : ℝ) : ℝ
```

Definition:

```lean
def omega (a r : ℝ) := a / (r^2 + a^2)
```

### `PhyslibElectromagnetism.Curved.Ingoing.generator`

Components of ∂ᵥ + Ω ∂ψ, extended at fixed Ω.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.generator (Ω : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) :
  ℝ
```

Definition:

```lean
def generator (Ω : ℝ) (i : Idx) : ℝ :=
  if i = V₀ then 1 else if i = P₃ then Ω else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.radius_pos`

The denominator of Ω is positive on the advanced chart.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.radius_pos {a : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) : 0 < x.val 3 (Sum.inr 0) ^ 2 + a ^ 2
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.normal`

On Δ = 0 the generator lowers to (Σ/(r²+a²)) dr.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.normal {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  ∑ j,
      PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x i j *
        PhyslibElectromagnetism.Curved.Ingoing.generator
          (PhyslibElectromagnetism.Curved.Ingoing.omega a (x.val 3 (Sum.inr 0))) j =
    if i = Sum.inr 0 then
      PhyslibElectromagnetism.Curved.Rotating.weight a x / (x.val 3 (Sum.inr 0) ^ 2 + a ^ 2)
    else 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0`

### `PhyslibElectromagnetism.Curved.Ingoing.null`

The generator has zero squared norm on both regular horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.null {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0) :
  have χ :=
    PhyslibElectromagnetism.Curved.Ingoing.generator
      (PhyslibElectromagnetism.Curved.Ingoing.omega a (x.val 3 (Sum.inr 0)));
  ∑ i, χ i * ∑ j, PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x i j * χ j = 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0`

### `PhyslibElectromagnetism.Curved.Ingoing.electric_potential`

Horizon electrostatic potential −A(χ) is Qr/(r²+a²).

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.electric_potential {a : ℝ} {x : SpaceTime} (Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  -∑ i,
        PhyslibElectromagnetism.Curved.Rotating.potential a Q x i *
          PhyslibElectromagnetism.Curved.Ingoing.generator
            (PhyslibElectromagnetism.Curved.Ingoing.omega a (x.val 3 (Sum.inr 0))) i =
    Q * x.val 3 (Sum.inr 0) / (x.val 3 (Sum.inr 0) ^ 2 + a ^ 2)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
