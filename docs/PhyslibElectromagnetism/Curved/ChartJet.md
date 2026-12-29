# First derivatives in the cosine chart

Module `PhyslibElectromagnetism.Curved.ChartJet`, source [`PhyslibElectromagnetism/Curved/ChartJet.lean`](../../../PhyslibElectromagnetism/Curved/ChartJet.lean).

These scalar expressions are shared by the Boyer–Lindquist and ingoing
Kerr–Newman calculations. The parameters of a jet specify the domain on
which its differentiation rules are valid. In the ingoing chart the
expressions use only reciprocals of Σ and 1−u², so the reference domain
can be chosen with a strictly positive horizon polynomial.

### `PhyslibElectromagnetism.Curved.Rotating.Jet`

A scalar field with its certified first partial derivatives on the
regular chart, in the order t,r,u,φ.

```lean
structure PhyslibElectromagnetism.Curved.Rotating.Jet (M a Q : ℝ) : Type
```

Definition:

```lean
structure Jet (M a Q : ℝ) where
  val : SpaceTime 3 → ℝ
  slope : Idx → SpaceTime 3 → ℝ
  diff : ∀ {x}, regular M a Q x → DifferentiableAt ℝ val x
  correct : ∀ {x}, regular M a Q x → ∀ i, ∂_ i val x = slope i x
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.C`

Constant scalar on the chart.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.C {M a Q : ℝ} (c : ℝ) :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def C (c : ℝ) : Jet M a Q :=
  ⟨fun _ => c, fun _ _ => 0, fun _ => differentiableAt_const _, fun _ i => deriv_const_at i c _⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.coord`

The coordinate function with its Kronecker derivative.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.coord {M a Q : ℝ}
  (j : PhyslibElectromagnetism.Curved.Idx) : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def coord (j : Idx) : Jet M a Q :=
  ⟨fun z => z j, fun i _ => if i = j then 1 else 0,
    fun _ => differentiableAt_coord j _, fun _ i => deriv_apply_self j i _⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.instZero`

The zero field and its four vanishing derivatives.

```lean
instance PhyslibElectromagnetism.Curved.Rotating.Jet.instZero {M a Q : ℝ} :
  Zero (PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
```

Definition:

```lean
instance : Zero (Jet M a Q) := ⟨C 0⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.instAdd`

Pointwise addition with the chart derivative of a sum.

```lean
instance PhyslibElectromagnetism.Curved.Rotating.Jet.instAdd {M a Q : ℝ} :
  Add (PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
```

Definition:

```lean
instance : Add (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z + g.val z, fun i z => f.slope i z + g.slope i z,
    fun hx => (f.diff hx).add (g.diff hx), fun hx i => by
      rw [deriv_add_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.instSub`

Pointwise subtraction with the chart derivative of a difference.

```lean
instance PhyslibElectromagnetism.Curved.Rotating.Jet.instSub {M a Q : ℝ} :
  Sub (PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
```

Definition:

```lean
instance : Sub (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z - g.val z, fun i z => f.slope i z - g.slope i z,
    fun hx => (f.diff hx).sub (g.diff hx), fun hx i => by
      rw [deriv_sub_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.instMul`

Pointwise multiplication with the chart product rule.

```lean
instance PhyslibElectromagnetism.Curved.Rotating.Jet.instMul {M a Q : ℝ} :
  Mul (PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
```

Definition:

```lean
instance : Mul (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z * g.val z, fun i z => f.slope i z * g.val z + f.val z * g.slope i z,
    fun hx => (f.diff hx).mul (g.diff hx), fun hx i => by
      rw [deriv_mul_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.instNeg`

Negation of both the field and its first derivatives.

```lean
instance PhyslibElectromagnetism.Curved.Rotating.Jet.instNeg {M a Q : ℝ} :
  Neg (PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
```

Definition:

```lean
instance : Neg (Jet M a Q) := ⟨fun f =>
  ⟨fun z => -f.val z, fun i z => -f.slope i z,
    fun hx => (f.diff hx).neg, fun hx i => by rw [deriv_neg_at, f.correct hx]⟩⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.recip`

Reciprocal only needs a nonvanishing denominator on the regular set.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.recip {M a Q : ℝ}
  (f : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q)
  (h : ∀ {z : SpaceTime}, PhyslibElectromagnetism.Curved.Rotating.regular M a Q z → f.val z ≠ 0) :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def recip (f : Jet M a Q) (h : ∀ {z}, regular M a Q z → f.val z ≠ 0) : Jet M a Q :=
  ⟨fun z => (f.val z)⁻¹, fun i z => -f.slope i z * (f.val z)⁻¹ * (f.val z)⁻¹,
    fun hx => (f.diff hx).inv (h hx), fun hx i => by
      rw [deriv_inv_at i (f.diff hx) (h hx), f.correct hx]⟩
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_zero`

Value of the zero field.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_zero {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.val 0 z = 0
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_zero`

Partial derivative of the zero field.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_zero {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.slope 0 i z = 0
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_add`

Value of a sum.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_add {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (z : SpaceTime) :
  (f + g).val z = f.val z + g.val z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_add`

Partial derivative of a sum.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_add {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (i : PhyslibElectromagnetism.Curved.Idx)
  (z : SpaceTime) : (f + g).slope i z = f.slope i z + g.slope i z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_sub`

Value of a difference.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_sub {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (z : SpaceTime) :
  (f - g).val z = f.val z - g.val z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_sub`

Partial derivative of a difference.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_sub {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (i : PhyslibElectromagnetism.Curved.Idx)
  (z : SpaceTime) : (f - g).slope i z = f.slope i z - g.slope i z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_mul`

Value of a product.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_mul {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (z : SpaceTime) :
  (f * g).val z = f.val z * g.val z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_mul`

Partial derivative of a product.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_mul {M a Q : ℝ}
  (f g : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (i : PhyslibElectromagnetism.Curved.Idx)
  (z : SpaceTime) : (f * g).slope i z = f.slope i z * g.val z + f.val z * g.slope i z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_neg`

Value of a negated field.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_neg {M a Q : ℝ}
  (f : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (z : SpaceTime) : (-f).val z = -f.val z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_neg`

Partial derivative of a negated field.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_neg {M a Q : ℝ}
  (f : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q) (i : PhyslibElectromagnetism.Curved.Idx)
  (z : SpaceTime) : (-f).slope i z = -f.slope i z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.B`

Square of the radius plus the squared rotation parameter.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.B {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def B : Jet M a Q := coord R₁ * coord R₁ + C (a^2)
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.Y`

Squared sine in the cosine chart.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.Y {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def Y : Jet M a Q := C 1 - coord U₂ * coord U₂
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.S`

The volume factor Σ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.S {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def S : Jet M a Q := coord R₁ * coord R₁ + C (a^2) * (coord U₂ * coord U₂)
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.D`

The horizon polynomial Δ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.D {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def D : Jet M a Q := B - C (2*M) * coord R₁ + C (Q^2)
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.s`

Inverse of Σ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.s {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def s : Jet M a Q := recip S fun hx => by simpa [S, C, coord, ← pow_two, weight, sigma] using hx.1
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.d`

Inverse of Δ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.d {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def d : Jet M a Q := recip D fun hx => by simpa [D, B, C, coord, ← pow_two, delta] using hx.2.1
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.y`

Inverse of 1−u².

```lean
def PhyslibElectromagnetism.Curved.Rotating.Jet.y {M a Q : ℝ} :
  PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def y : Jet M a Q := recip Y fun hx => by simpa [Y, C, coord, ← pow_two] using hx.2.2
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_S`

Value of Σ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_S {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.S.val z =
    PhyslibElectromagnetism.Curved.Rotating.weight a z
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_D`

Value of Δ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_D {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.D.val z =
    PhyslibElectromagnetism.Curved.Rotating.delta M a Q (z.val 3 (Sum.inr 0))
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_Y`

Value of 1−u² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_Y {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.Y.val z = 1 - z.val 3 (Sum.inr 1) ^ 2
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_B`

Value of r² + a² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_B {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.B.val z = z.val 3 (Sum.inr 0) ^ 2 + a ^ 2
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_s`

Partial derivative of the reciprocal of Σ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_s {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.s.slope i z =
    -PhyslibElectromagnetism.Curved.Rotating.Jet.S.slope i z *
        (PhyslibElectromagnetism.Curved.Rotating.weight a z)⁻¹ *
      (PhyslibElectromagnetism.Curved.Rotating.weight a z)⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_d`

Partial derivative of the reciprocal of Δ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_d {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.d.slope i z =
    -PhyslibElectromagnetism.Curved.Rotating.Jet.D.slope i z *
        (PhyslibElectromagnetism.Curved.Rotating.delta M a Q (z.val 3 (Sum.inr 0)))⁻¹ *
      (PhyslibElectromagnetism.Curved.Rotating.delta M a Q (z.val 3 (Sum.inr 0)))⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_y`

Partial derivative of the reciprocal of 1−u² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_y {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.y.slope i z =
    -PhyslibElectromagnetism.Curved.Rotating.Jet.Y.slope i z * (1 - z.val 3 (Sum.inr 1) ^ 2)⁻¹ *
      (1 - z.val 3 (Sum.inr 1) ^ 2)⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_s`

Value of the reciprocal of Σ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_s {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.s.val z =
    (PhyslibElectromagnetism.Curved.Rotating.weight a z)⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_d`

Value of the reciprocal of Δ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_d {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.d.val z =
    (PhyslibElectromagnetism.Curved.Rotating.delta M a Q (z.val 3 (Sum.inr 0)))⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.val_y`

Value of the reciprocal of 1−u² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.val_y {M a Q : ℝ} (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.y.val z = (1 - z.val 3 (Sum.inr 1) ^ 2)⁻¹
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_B`

Partial derivative of r² + a² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_B {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.B.slope i z =
    if i = Sum.inr 0 then 2 * z.val 3 (Sum.inr 0) else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_D`

Partial derivative of Δ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_D {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.D.slope i z =
    if i = Sum.inr 0 then 2 * (z.val 3 (Sum.inr 0) - M) else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_Y`

Partial derivative of 1−u² in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_Y {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.Y.slope i z =
    if i = Sum.inr 1 then -(2 * z.val 3 (Sum.inr 1)) else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.Jet.slope_S`

Partial derivative of Σ in the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.Jet.slope_S {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.Jet.S.slope i z =
    if i = Sum.inr 0 then 2 * z.val 3 (Sum.inr 0)
    else if i = Sum.inr 1 then 2 * a ^ 2 * z.val 3 (Sum.inr 1) else 0
```
