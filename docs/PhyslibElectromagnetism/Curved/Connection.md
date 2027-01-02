# Kerr–Newman connection in the cosine chart

Module `PhyslibElectromagnetism.Curved.Connection`, source [`PhyslibElectromagnetism/Curved/Connection.lean`](../../../PhyslibElectromagnetism/Curved/Connection.lean).

The GRKit curvature check uses rational functions of r and u = cos θ.
Here the chart and its Levi-Civita connection are Physlib's. To differentiate
the nonconstant coefficients twice, we store a first derivative with a proof
for each scalar expression on the regular chart. We first differentiate the
metric to verify a sparse table of connection coefficients. The same rules
then differentiate that table in the Ricci contraction. No derivative tables
or values of the curvature are assumed.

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
