# Kerr–Newman connection in the cosine chart

Module `PhyslibElectromagnetism.Curved.Connection`, source [`PhyslibElectromagnetism/Curved/Connection.lean`](../../../PhyslibElectromagnetism/Curved/Connection.lean).

The GRKit curvature check uses rational functions of r and u = cos θ.
Here the chart and its Levi-Civita connection are Physlib's. To differentiate
the nonconstant coefficients twice, we store a first derivative with a proof
for each scalar expression on the regular chart. We first differentiate the
metric to verify a sparse table of connection coefficients. The same rules
then differentiate that table in the Ricci contraction. No derivative tables
or values of the curvature are assumed.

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

### `PhyslibElectromagnetism.Curved.Rotating.connection`

Sparse table of connection coefficients, grouped by the upper index.
The two Killing directions couple only to a radial or polar index.

```lean
def PhyslibElectromagnetism.Curved.Rotating.connection (M a Q : ℝ)
  (k i j : PhyslibElectromagnetism.Curved.Idx) : PhyslibElectromagnetism.Curved.Rotating.Jet M a Q
```

Definition:

```lean
def connection (M a Q : ℝ) (k i j : Idx) : Jet M a Q :=
  let r : Jet M a Q := coord R₁
  let u : Jet M a Q := coord U₂
  let w : Jet M a Q := B - D
  let H : Jet M a Q := r*w - C M*S
  let V : Jet M a Q := C (a^2)*u*w*s*s
  if k = T₀ ∨ k = P₃ then
    if (i = R₁ ∧ j = T₀) ∨ (j = R₁ ∧ i = T₀) then
      (if k = T₀ then B else C a)*H*s*s*d
    else if (i = U₂ ∧ j = T₀) ∨ (j = U₂ ∧ i = T₀) then
      if k = T₀ then V else C a*u*w*s*s*y
    else if (i = R₁ ∧ j = P₃) ∨ (j = R₁ ∧ i = P₃) then
      if k = T₀ then C (-a)*Y*(B*H + r*w*S)*s*s*d
      else (r*S*(D - C (a^2)*Y)-C (a^2)*Y*H)*s*s*d
    else if (i = U₂ ∧ j = P₃) ∨ (j = U₂ ∧ i = P₃) then
      if k = T₀ then C (-a)*Y*V else -u*y - V
    else 0
  else if i = T₀ ∧ j = T₀ then
    if k = R₁ then D*H*s*s*s else Y*V*s
  else if (i = T₀ ∧ j = P₃) ∨ (j = T₀ ∧ i = P₃) then
    if k = R₁ then C (-a)*Y*D*H*s*s*s else C (-a)*Y*u*w*B*s*s*s
  else if i = P₃ ∧ j = P₃ then
    if k = R₁ then Y*D*(C (a^2)*Y*H-r*S*S)*s*s*s
    else Y*u*(B*B*B-C (a^2)*Y*D*(B+S))*s*s*s
  else if i = R₁ ∧ j = R₁ then
    if k = R₁ then r*s - (r-C M)*d else C (-(a^2))*u*Y*s*d
  else if i = U₂ ∧ j = U₂ then
    if k = R₁ then -D*r*s*y else C (a^2)*u*s + u*y
  else if (i = R₁ ∧ j = U₂) ∨ (j = R₁ ∧ i = U₂) then
    if k = R₁ then C (a^2)*u*s else r*s
  else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.chart`

The Kerr–Newman metric as a Physlib coordinate metric. Its domain
excludes the polar axes, ring singularity and coordinate horizons.

```lean
def PhyslibElectromagnetism.Curved.Rotating.chart (M a Q : ℝ) : GeneralRelativity.CoordinateMetric
```

Definition:

```lean
def chart (M a Q : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (metric M a Q) (inverse M a Q) {z | regular M a Q z}
    (metric_symm M a Q) (fun _ hz => inverse_metric hz)
```

### `PhyslibElectromagnetism.Curved.Rotating.chart_g`

The covariant components of the Physlib chart reproduce the rotating metric.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.chart_g (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).gComp x i j =
    PhyslibElectromagnetism.Curved.Rotating.metric M a Q x i j
```

### `PhyslibElectromagnetism.Curved.Rotating.chart_gi`

The contravariant components of the Physlib chart reproduce the supplied inverse.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.chart_gi (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).ginvComp x i j =
    PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x i j
```

### `PhyslibElectromagnetism.Curved.Rotating.christoffel`

All 64 entries of the connection table follow from the metric.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.christoffel {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).christoffel x k i j =
    (PhyslibElectromagnetism.Curved.Rotating.connection M a Q k i j).val x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.regular_nhds`

Each regular point has a neighbourhood where all three denominators
remain nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.regular_nhds {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  ∀ᶠ (z : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Rotating.regular M a Q z
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.ricci`

Ricci curvature computed from the metric in Physlib's Riemann convention.
The off-diagonal tφ component is retained.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.ricci {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).ricciComp x i j =
    PhyslibElectromagnetism.Curved.Rotating.ricciTarget M a Q x i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.scalar_zero`

The scalar curvature vanishes, including for nonzero charge and spin.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.scalar_zero {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).ricciScalar x = 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.einstein`

Every component of Einstein's equation, using the two-form obtained
by differentiating the potential and the curvature obtained by differentiating
the metric. The electromagnetic stress is the only source.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.einstein {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).einsteinComp x i j =
    8 * Real.pi *
      PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.Rotating.metric M a Q x)
        (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
        i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`
