# Kerr–Newman connection in the advanced chart

Module `PhyslibElectromagnetism.Curved.IngoingGamma`, source [`PhyslibElectromagnetism/Curved/IngoingGamma.lean`](../../../PhyslibElectromagnetism/Curved/IngoingGamma.lean).

Differentiate the regular metric, then differentiate the resulting
Levi-Civita coefficients. All reciprocal jets have denominators Σ or
1−u². The zero-mass reference domain is used only to justify those
derivatives. The metric, connection and curvature retain the physical M.

### `PhyslibElectromagnetism.Curved.Ingoing.radial`

The physical horizon polynomial on the reference jet domain.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.radial {a Q : ℝ} (M : ℝ) :
  PhyslibElectromagnetism.Curved.Rotating.Jet 0 a Q
```

Definition:

```lean
def radial (M : ℝ) : Jet 0 a Q :=
  B - C (2*M) * Jet.coord R₁ + C (Q^2)
```

### `PhyslibElectromagnetism.Curved.Ingoing.radial_val`

Value of the horizon jet, including the physical mass.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.radial_val {M a Q : ℝ} (z : SpaceTime) :
  (PhyslibElectromagnetism.Curved.Ingoing.radial M).val z =
    PhyslibElectromagnetism.Curved.Rotating.delta M a Q (z.val 3 (Sum.inr 0))
```

### `PhyslibElectromagnetism.Curved.Ingoing.radial_slope`

Partial derivatives of the horizon polynomial.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.radial_slope {M a Q : ℝ}
  (i : PhyslibElectromagnetism.Curved.Idx) (z : SpaceTime) :
  (PhyslibElectromagnetism.Curved.Ingoing.radial M).slope i z =
    if i = Sum.inr 0 then 2 * (z.val 3 (Sum.inr 0) - M) else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.connection`

Levi-Civita coefficients in advanced coordinates, grouped by the
symmetric pair of lower indices. The radial-radial terms all vanish.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.connection (M a Q : ℝ)
  (k i j : PhyslibElectromagnetism.Curved.Idx) : PhyslibElectromagnetism.Curved.Rotating.Jet 0 a Q
```

Definition:

```lean
def connection (M a Q : ℝ) (k i j : Idx) : Jet 0 a Q :=
  let r : Jet 0 a Q := Jet.coord R₁
  let u : Jet 0 a Q := Jet.coord U₂
  let D : Jet 0 a Q := radial M
  let w := B - D
  let H := r*w - C M*S
  let V := C (a^2)*u*w*s*s
  let Z := if k = V₀ then B else if k = R₁ then D else C a
  if i = V₀ ∧ j = V₀ then
    if k = U₂ then Y*V*s else Z*H*s*s*s
  else if (i = R₁ ∧ j = V₀) ∨ (j = R₁ ∧ i = V₀) then
    if k = R₁ then -H*s*s else 0
  else if (i = U₂ ∧ j = V₀) ∨ (j = U₂ ∧ i = V₀) then
    if k = V₀ then V else if k = P₃ then C a*u*w*s*s*y else 0
  else if (i = V₀ ∧ j = P₃) ∨ (j = V₀ ∧ i = P₃) then
    if k = U₂ then C (-a)*Y*u*w*B*s*s*s else C (-a)*Y*Z*H*s*s*s
  else if (i = R₁ ∧ j = U₂) ∨ (j = R₁ ∧ i = U₂) then
    if k = U₂ then r*s else if k = P₃ then C a*u*s*y else C (a^2)*u*s
  else if (i = R₁ ∧ j = P₃) ∨ (j = R₁ ∧ i = P₃) then
    if k = V₀ then C a*Y*r*s else if k = R₁ then C a*Y*(H+S*r)*s*s
    else if k = U₂ then C (-a)*Y*u*s else r*s
  else if i = U₂ ∧ j = U₂ then
    if k = U₂ then u*B*s*y else -Z*r*s*y
  else if (i = U₂ ∧ j = P₃) ∨ (j = U₂ ∧ i = P₃) then
    if k = V₀ then C (-a)*Y*V else if k = P₃ then -u*y - V else 0
  else if i = P₃ ∧ j = P₃ then
    if k = U₂ then Y*u*(B*B*B-C (a^2)*Y*D*(B+S))*s*s*s
    else Z*Y*(C (a^2)*Y*H-r*S*S)*s*s*s
  else 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.christoffel`

All 64 entries of the connection table follow from the metric.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.christoffel {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel x k i j =
    (PhyslibElectromagnetism.Curved.Ingoing.connection M a Q k i j).val x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
