# A bifurcation chart at either simple Kerr–Newman horizon

Module `PhyslibElectromagnetism.Curved.Bifurcation`, source [`PhyslibElectromagnetism/Curved/Bifurcation.lean`](../../../PhyslibElectromagnetism/Curved/Bifurcation.lean).

Use the exponential coordinate of GRKitChecks.Kruskal on the advanced
side and a linear radial product, so that no inverse special function
is needed. In the order (V,U,u,φ), set r = h + UV, u = cos θ,
v = log |V| / κ and ψ = φ + Ωv, where κ = (h−M)/(h²+a²).
U and V have independent signs. Unlike the advanced chart, this chart
contains U = V = 0. It is not asserted that both coordinate functions
are optical functions away from the horizons for nonzero spin.

Use (−,+,+,+), G = c = 1 and Gaussian charge. The formulae contain
neither 1/U nor 1/V. Subtract the constant horizon value of A(χ)
before passing to the new gauge. See the overlap proof for the
pullback from the advanced solution.

### `PhyslibElectromagnetism.Curved.Kruskal.Simple`

Horizon hypotheses for a bifurcation chart. A double root has
zero surface gravity and requires a different construction.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Simple (M a Q h : ℝ) : Prop
```

Definition:

```lean
structure Simple (M a Q h : ℝ) : Prop where
  root : delta M a Q h = 0
  slope : h - M ≠ 0
  radius : h^2 + a^2 ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.offset`

Signed radial offset.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.offset (x : SpaceTime) : ℝ
```

Definition:

```lean
def offset (x : SpaceTime 3) := x U₁ * x V₀
```

### `PhyslibElectromagnetism.Curved.Kruskal.radius`

Radius, with no restriction to the positive sheet.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.radius (h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def radius (h : ℝ) (x : SpaceTime 3) := h + offset x
```

### `PhyslibElectromagnetism.Curved.Kruskal.scale`

Σ on the bifurcation chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.scale (a h : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def scale (a h : ℝ) (x : SpaceTime 3) := sigma a (radius h x) (x Z₂)
```

### `PhyslibElectromagnetism.Curved.Kruskal.valid`

Away from the ring and the coordinate axes.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.valid (a h : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def valid (a h : ℝ) (x : SpaceTime 3) : Prop :=
  scale a h x ≠ 0 ∧ 1 - x Z₂ ^ 2 ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.factor`

Δ factors by UV without a choice of sign of the root.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.factor {M a Q h : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Rotating.delta M a Q
      (PhyslibElectromagnetism.Curved.Kruskal.radius h x) =
    PhyslibElectromagnetism.Curved.Kruskal.offset x *
      (PhyslibElectromagnetism.Curved.Kruskal.offset x + 2 * (h - M))
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`

### `PhyslibElectromagnetism.Curved.Kruskal.coefficients`

Components of the rotating bifurcation metric, expressed using
the analytic coefficient functions of r and u.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.coefficients (d a S B L Y U V : ℝ) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def coefficients (d a S B L Y U V : ℝ) : Tensor :=
  let z := U*V
  let D := z*(z+2*d)
  let n := (S-z*L)/d
  let p := a*L/d
  frame (U^2 * (2*n*L - n^2 + Y*p^2)/S) n
    (U*Y*(a*((z+2*d)*n-S) + B*p)/S) 0 (-a*Y*V) (S/Y) (Y*(B^2-a^2*D*Y)/S)
```

### `PhyslibElectromagnetism.Curved.Kruskal.bridge`

Covariant metric continued through the two branches and their intersection.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.bridge (M a h : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def bridge (M a h : ℝ) (x : SpaceTime 3) : Tensor :=
  let r := radius h x
  coefficients (h-M) a (scale a h x) (r^2+a^2) (r+h) (1-x Z₂ ^ 2) (x U₁) (x V₀)
```

### `PhyslibElectromagnetism.Curved.Kruskal.gaugeField`

A regular electromagnetic potential across the bifurcation surface.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.gaugeField (M a Q h : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gaugeField (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  let r := radius h x
  if i = V₀ then Q*x U₁*(h*r - a^2*x Z₂ ^ 2)/((h-M)*scale a h x)
  else if i = P₃ then Q*r*a*(1 - x Z₂ ^ 2)/scale a h x else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.determinant`

The Jacobian factor (h²+a²)/(h−M) stays nonzero even at the
bifurcation surface, where the advanced coordinate v is undefined.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.determinant {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x)).det =
    -((h ^ 2 + a ^ 2) / (h - M)) ^ 2 * PhyslibElectromagnetism.Curved.Kruskal.scale a h x ^ 2
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.nonsingular`

The extended tensor has no degeneracy at either branch of the horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.nonsingular {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x)).det < 0
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.analytic`

Analyticity includes U = V = 0. The field is specified by a
potential so its exterior derivative also extends there.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.analytic {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun z => PhyslibElectromagnetism.Curved.Kruskal.bridge M a h z i j) x ∧
    AnalyticAt ℝ (fun z => PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h z i) x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
