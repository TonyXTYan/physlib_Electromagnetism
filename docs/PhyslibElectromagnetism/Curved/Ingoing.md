# A chart through the Kerr–Newman horizons

Module `PhyslibElectromagnetism.Curved.Ingoing`, source [`PhyslibElectromagnetism/Curved/Ingoing.lean`](../../../PhyslibElectromagnetism/Curved/Ingoing.lean).

Use advanced coordinates (v,r,u,ψ), u = cos θ. Relative to GRKit's
Kerr–Schild radial shift, v is the Kerr–Schild time plus r. The azimuth
has the same shift as in grkit-metric/src/kerr_schild.rs. There is no
factor of Δ in any denominator. Coordinates have orientation (v,r,u,ψ)
and use the same signature (−,+,+,+) and units G = c = 1 as Rotating.
The physical angular strip is −1 < u < 1.

### `PhyslibElectromagnetism.Curved.Ingoing.regular`

Regularity is independent of mass and charge. Exclude Σ = 0
and the coordinate axes. In particular, Δ is allowed to vanish.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.regular (a : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def regular (a : ℝ) (x : SpaceTime 3) : Prop :=
  weight a x ≠ 0 ∧ 1 - x U₂ ^ 2 ≠ 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.reference`

On this domain a reference radial polynomial with zero mass has no
zero. This lets us reuse chart derivatives and the mass-independent
Maxwell density even where the physical horizon polynomial vanishes.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.reference {a : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) (Q : ℝ) :
  PhyslibElectromagnetism.Curved.Rotating.regular 0 a Q x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.nearby`

Both coordinate denominators remain nonzero in a neighbourhood.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.nearby {a : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  ∀ᶠ (z : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Ingoing.regular a z
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.sum4`

Sum over the four chart directions.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.sum4 (f : PhyslibElectromagnetism.Curved.Idx → ℝ) :
  ∑ i, f i = f (Sum.inl 0) + (f (Sum.inr 0) + f (Sum.inr 1) + f (Sum.inr 2))
```

### `PhyslibElectromagnetism.Curved.Ingoing.radius_identity`

Split the equatorial radius factor into Σ and the angular term.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.radius_identity (a : ℝ) (x : SpaceTime) :
  x.val 3 (Sum.inr 0) ^ 2 + a ^ 2 =
    PhyslibElectromagnetism.Curved.Rotating.weight a x + a ^ 2 * (1 - x.val 3 (Sum.inr 1) ^ 2)
```

### `PhyslibElectromagnetism.Curved.Ingoing.frame`

Symmetric components in the v,r,ψ block with a separate polar component.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.frame {α : Type} [Zero α] (vv vr vp rr rp uu pp : α)
  (i j : PhyslibElectromagnetism.Curved.Idx) : α
```

Definition:

```lean
def frame {α : Type} [Zero α] (vv vr vp rr rp uu pp : α) (i j : Idx) : α :=
  if i = V₀ then if j = V₀ then vv else if j = R₁ then vr else if j = P₃ then vp else 0
  else if i = R₁ then if j = V₀ then vr else if j = R₁ then rr else if j = P₃ then rp else 0
  else if i = P₃ then if j = V₀ then vp else if j = R₁ then rp else if j = P₃ then pp else 0
  else if j = U₂ then uu else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.metric`

The regular ingoing metric. The radial coordinate vector is null.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.metric (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def metric (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame ((a^2*Y-D)/S) 1 (-a*Y*(B-D)/S) 0 (-a*Y) (S/Y) (Y*(B^2-a^2*D*Y)/S)
```

### `PhyslibElectromagnetism.Curved.Ingoing.inverse`

The inverse in advanced coordinates has gʳʳ = Δ/Σ.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.inverse (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def inverse (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame (a^2*Y/S) (B/S) (a/S) (D/S) (a/S) (Y/S) (1/(S*Y))
```

### `PhyslibElectromagnetism.Curved.Ingoing.source`

Explicit source array to compare with the independent Ricci calculation.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.source (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def source (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame (Q^2*(D+a^2*Y)/S^3) (-Q^2/S^2) (-Q^2*a*Y*(D+B)/S^3) 0 (Q^2*a*Y/S^2)
    (Q^2/(S*Y)) (Q^2*Y*(B^2+a^2*D*Y)/S^3)
```

### `PhyslibElectromagnetism.Curved.Ingoing.symmetry`

Both metric arrays are symmetric, including on a horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.symmetry (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x i j =
      PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x j i ∧
    PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x i j =
      PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x j i
```

### `PhyslibElectromagnetism.Curved.Ingoing.product`

The mixed-index identity holds without dividing by Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.product {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x i k *
        PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x k j =
    if i = j then 1 else 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.chart`

Physlib coordinate metric including the zero set of Δ.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.chart (M a Q : ℝ) : GeneralRelativity.CoordinateMetric
```

Definition:

```lean
def chart (M a Q : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (metric M a Q) (inverse M a Q) {z | regular a z}
    (fun z i j => (symmetry M a Q z i j).1) (fun _ hz => product M Q hz)
```

### `PhyslibElectromagnetism.Curved.Ingoing.chart_g`

Covariant components of the advanced chart.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.chart_g (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).gComp x i j =
    PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x i j
```

### `PhyslibElectromagnetism.Curved.Ingoing.chart_gi`

Inverse components of the advanced chart.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.chart_gi (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).ginvComp x i j =
    PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x i j
```

### `PhyslibElectromagnetism.Curved.Ingoing.determinant`

The determinant fixes the same volume factor Σ on and off the horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.determinant {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x)).det =
    -1 / PhyslibElectromagnetism.Curved.Rotating.weight a x ^ 2
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
