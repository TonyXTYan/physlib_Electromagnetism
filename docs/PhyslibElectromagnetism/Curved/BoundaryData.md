# Asymptotic data for every Schwarzschild electromagnetic solution

Module `PhyslibElectromagnetism.Curved.BoundaryData`, source [`PhyslibElectromagnetism/Curved/BoundaryData.lean`](../../../PhyslibElectromagnetism/Curved/BoundaryData.lean).

In geometric units G = c = 1 and at positive real frequency, the
normalised Wronskian is the signed area of two rotating coefficient
pairs. Two horizon-normalised solutions therefore span every solution,
including ones given only through the differential equation. This
proves existence of both asymptotic limits and uniqueness from data
at either end without assuming an asymptotic expansion.

### `PhyslibElectromagnetism.Curved.Interaction.coefficients`

Undo the free rotation at phase θ.

```lean
def PhyslibElectromagnetism.Curved.Interaction.coefficients (θ a b : ℝ) : ℝ × ℝ
```

Definition:

```lean
def coefficients (θ a b : ℝ) : ℝ × ℝ :=
  (a * Real.cos θ - b * Real.sin θ, a * Real.sin θ + b * Real.cos θ)
```

### `PhyslibElectromagnetism.Curved.Interaction.data`

Rotating coefficients of any real mode, using its actual radial
derivative for the momentum.

```lean
def PhyslibElectromagnetism.Curved.Interaction.data (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (M ω r : ℝ) : ℝ × ℝ
```

Definition:

```lean
def data (m : Mode) (M ω r : ℝ) : ℝ × ℝ :=
  coefficients (phase M ω r) (m.R r) (m.momentum (schwarzschild M) r / ω)
```

### `PhyslibElectromagnetism.Curved.Interaction.area`

Signed area of a pair of real coefficient vectors.

```lean
def PhyslibElectromagnetism.Curved.Interaction.area (x y : ℝ × ℝ) : ℝ
```

Definition:

```lean
def area (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1
```

### `PhyslibElectromagnetism.Curved.Interaction.traceAt`

Endpoint data from the limit of the demodulated radial wave and
momentum. The filter is normally the horizon or spatial infinity.

```lean
def PhyslibElectromagnetism.Curved.Interaction.traceAt
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω : ℝ) (F : Filter ℝ) (x : ℝ × ℝ) : Prop
```

Definition:

```lean
def traceAt (m : Mode) (M ω : ℝ) (F : Filter ℝ) (x : ℝ × ℝ) : Prop :=
  Tendsto (data m M ω) F (𝓝 x)
```

### `PhyslibElectromagnetism.Curved.Interaction.combine`

Linear combination with scalar coordinates x in the ordered frame
(u,v).

```lean
def PhyslibElectromagnetism.Curved.Interaction.combine (u v x : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def combine (u v x : ℝ × ℝ) : ℝ × ℝ :=
  (u.1*x.1 + v.1*x.2, u.2*x.1 + v.2*x.2)
```

### `PhyslibElectromagnetism.Curved.Interaction.recover`

Undoing the rotation recovers both coefficients.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.recover (θ : ℝ) (x : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.coefficients θ
      (PhyslibElectromagnetism.Curved.Interaction.position θ x)
      (PhyslibElectromagnetism.Curved.Interaction.speed θ x) =
    x
```

### `PhyslibElectromagnetism.Curved.Interaction.recover_wave`

The coordinate-radius field is determined pointwise by the data.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.recover_wave
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω r : ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.position
      (PhyslibElectromagnetism.Curved.Interaction.phase M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data m M ω r) =
    m.R r
```

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.data_eq`

On the open exterior the coefficients of the reconstructed wave
are precisely the ones evolved by the compact flow.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.data_eq {l : ℕ} {M ω r : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hw : 0 < ω) («δ» : ℝ) (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.data
      (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q) M ω r =
    q (PhyslibElectromagnetism.Curved.Interaction.compact M r)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hw : 0 < ω`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.horizon`

The horizon data of the reconstructed solution is the prescribed
initial value.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.horizon {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hw : 0 < ω) («δ» : ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.traceAt
    (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q) M ω
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.trajectory.infinity`

The limiting coefficients at infinity are read off at the second
endpoint of the compact interval.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.trajectory.infinity {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {q : ℝ → ℝ × ℝ} (h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q) (hM : 0 < M)
  (hw : 0 < ω) («δ» : ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.traceAt
    (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q) M ω Filter.atTop (q 1)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.trajectory l M ω x q`
- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.area_eq`

Normalised radial current in the rotating frame.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.area_eq
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω r : ℝ) :
  PhyslibElectromagnetism.Curved.Interaction.area
      (PhyslibElectromagnetism.Curved.Interaction.data m M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data n M ω r) =
    m.current n (GeneralRelativity.Metrics.Spherical.schwarzschild M) r / ω
```

### `PhyslibElectromagnetism.Curved.Interaction.area_const`

The signed area is the same at any two exterior radii.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.area_const {l : ℕ} {M ω r : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) {s : ℝ} (hr : 2 * M < r)
  (hs : 2 * M < s) :
  PhyslibElectromagnetism.Curved.Interaction.area
      (PhyslibElectromagnetism.Curved.Interaction.data m M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data n M ω r) =
    PhyslibElectromagnetism.Curved.Interaction.area
      (PhyslibElectromagnetism.Curved.Interaction.data m M ω s)
      (PhyslibElectromagnetism.Curved.Interaction.data n M ω s)
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `hr : 2 * M < r`
- `hs : 2 * M < s`

### `PhyslibElectromagnetism.Curved.Interaction.area_trace`

The signed area of any two traces equals the signed area in the
interior, for any nontrivial filter supported on the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.area_trace {l : ℕ} {M ω r : ℝ} {x y : ℝ × ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) {F : Filter ℝ} [F.NeBot]
  (he : ∀ᶠ (s : ℝ) in F, 2 * M < s)
  (hx : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω F x)
  (hy : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω F y) (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.area
      (PhyslibElectromagnetism.Curved.Interaction.data m M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data n M ω r) =
    PhyslibElectromagnetism.Curved.Interaction.area x y
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `[F.NeBot]`
- `he : ∀ᶠ (s : ℝ) in F, 2 * M < s`
- `hx : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω F x`
- `hy : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω F y`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.Frame`

A real fundamental pair with its transfer columns. Its initial
frame is fixed at the horizon, including the choice of phase.

```lean
structure PhyslibElectromagnetism.Curved.Interaction.Frame (l : ℕ) (M ω : ℝ) : Type
```

Definition:

```lean
structure Frame (l : ℕ) (M ω : ℝ) where
  /-- The mode with cosine data at the horizon. -/
  left : Mode
  /-- The mode with sine data at the horizon. -/
  right : Mode
  /-- First transfer column, read at infinity. -/
  u : ℝ × ℝ
  /-- Second transfer column, read at infinity. -/
  v : ℝ × ℝ
  /-- Radial equation for the first solution. -/
  first : solution l left M ω
  /-- Radial equation for the second solution. -/
  second : solution l right M ω
  /-- Horizon normalisation of the first solution. -/
  h₁ : traceAt left M ω (𝓝[>] (2*M)) (1,0)
  /-- Horizon normalisation of the second solution. -/
  h₂ : traceAt right M ω (𝓝[>] (2*M)) (0,1)
  /-- Asymptotic data of the first solution at infinity. -/
  i₁ : traceAt left M ω atTop u
  /-- Asymptotic data of the second solution at infinity. -/
  i₂ : traceAt right M ω atTop v
```

### `PhyslibElectromagnetism.Curved.Interaction.frame_exists`

Existence of a normalised fundamental pair for arbitrary multipole
degree and positive mass and frequency.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.frame_exists {M ω : ℝ} (l : ℕ) (hM : 0 < M)
  (hw : 0 < ω) : Nonempty (PhyslibElectromagnetism.Curved.Interaction.Frame l M ω)
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.unit`

Unit determinant at every exterior radius.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.unit {l : ℕ} {M ω r : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.area
      (PhyslibElectromagnetism.Curved.Interaction.data P.left M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data P.right M ω r) =
    1
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.determinant`

The transfer matrix has determinant one.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.determinant {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) :
  PhyslibElectromagnetism.Curved.Interaction.area P.u P.v = 1
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.coords`

Coordinates computed from the field and momentum at a single finite
radius. No endpoint limit is used in the definition.

```lean
def PhyslibElectromagnetism.Curved.Interaction.Frame.coords {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) : ℝ × ℝ
```

Definition:

```lean
def coords (m : Mode) : ℝ × ℝ :=
  let r := 2*M+1
  (area (data m M ω r) (data P.right M ω r), area (data P.left M ω r) (data m M ω r))
```

### `PhyslibElectromagnetism.Curved.Interaction.Frame.expansion`

At every radius, the same real coordinates recover the full state
of any solution, including at a turning point.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.expansion {l : ℕ} {M ω r : ℝ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) (hr : 2 * M < r) :
  PhyslibElectromagnetism.Curved.Interaction.data m M ω r =
    PhyslibElectromagnetism.Curved.Interaction.combine
      (PhyslibElectromagnetism.Curved.Interaction.data P.left M ω r)
      (PhyslibElectromagnetism.Curved.Interaction.data P.right M ω r) (P.coords m)
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.traces`

Both asymptotic limits follow just from the C² exterior equation.
The matrix with columns u,v transports the horizon coefficients to
the infinity coefficients.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.traces {l : ℕ} {M ω : ℝ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) :
  PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
      (P.coords m) ∧
    PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω Filter.atTop
      (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v (P.coords m))
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.at_infinity`

Any prescribed horizon coefficients give the same infinity data,
independent of the choice of compact solution or time phase.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.at_infinity {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (a :
    PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
      x) :
  PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω Filter.atTop
    (PhyslibElectromagnetism.Curved.Interaction.combine P.u P.v x)
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M))) x`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.unique`

Equal data at the horizon determine the same solution everywhere
on the exterior. Equality is asserted only for the radial profiles.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.unique {l : ℕ} {M ω : ℝ} {x : ℝ × ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω)
  (a :
    PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
      x)
  (b :
    PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
      x) :
  Set.EqOn m.R n.R (Set.Ioi (2 * M))
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M))) x`
- `b : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M))) x`
