# Static Schwarzschild self-force and the required history contribution

Module `PhyslibElectromagnetism.Curved.StaticTail`, source [`PhyslibElectromagnetism/Curved/StaticTail.lean`](../../../PhyslibElectromagnetism/Curved/StaticTail.lean).

Compute acceleration and projected jerk along an explicit proper-time
worldline using Physlib's Levi-Civita connection. The local terms of
the DeWitt–Brehme–Hobbs model vanish separately for every static
Schwarzschild observer. Consequently any such decomposition reproducing
the Smith–Will radial limit must obtain it entirely from the history
term. This is a constraint on the integral, not a construction of the
retarded Green function.

The source in the axial electrostatic solution may be placed at any
latitude by choice of polar axis. We compare physical radial scalars
at equal areal radius and use a regular angular chart to evaluate
the local geometry of a stationary worldline.

### `PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior`

Stationary exterior observer has positive lapse, off the polar axes.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior (M : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def Exterior (M : ℝ) (x : SpaceTime 3) :=
  0 < M ∧ 2*M < radius x ∧ Real.sin (polar x) ≠ 0
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.lapse`

Lapse at the observer's fixed position.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Static.lapse (M : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def lapse (M : ℝ) (x : SpaceTime 3) := Real.sqrt ((schwarzschild M).metricFn (radius x))
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.observer`

Coordinate components of the static unit velocity.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Static.observer (M : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def observer (M : ℝ) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = T₀ then (lapse M x)⁻¹ else 0
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.line`

Worldline through x with proper-time parameter τ.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Static.line (M : ℝ) (x : SpaceTime) (τ : ℝ) : SpaceTime
```

Definition:

```lean
def line (M : ℝ) (x : SpaceTime 3) (τ : ℝ) : SpaceTime 3 :=
  ⟨fun i => x i + τ * observer M x i⟩
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.tangent`

The static velocity is the actual coordinate derivative of the line.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.tangent (M τ : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun t => (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x t).val 3 i)
    (PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x i) τ
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.lapse_pos`

Conversion between the orthonormal frame and coordinate time is regular.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.lapse_pos {M : ℝ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) :
  0 < PhyslibElectromagnetism.Curved.SelfForce.Static.lapse M x ∧
    PhyslibElectromagnetism.Curved.SelfForce.Static.lapse M x ^ 2 =
      (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn
        (GeneralRelativity.Metrics.Spherical.radius x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.normalised`

The affine parameter is normalised to proper time.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.normalised {M : ℝ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) (τ : ℝ) :
  PhyslibElectromagnetism.Curved.Charged.pair
      (GeneralRelativity.Metrics.Spherical.gComp
        (GeneralRelativity.Metrics.Spherical.schwarzschild M)
        (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
      (PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x)
      (PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x) =
    -1
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.acceleration_eq`

Acceleration is radial and nonzero. In Schwarzschild coordinates
aʳ = M/r², including the contribution of the time connection.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.acceleration_eq {M : ℝ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) (τ : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.SelfForce.acceleration
      (GeneralRelativity.Metrics.Spherical.toCoordinateMetric
        (GeneralRelativity.Metrics.Spherical.schwarzschild M))
      (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x)
      (fun x_1 => PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x) τ i =
    if i = Sum.inr 0 then M / GeneralRelativity.Metrics.Spherical.radius x ^ 2 else 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.jerk_eq`

Only the temporal component of covariant jerk survives.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.jerk_eq {M : ℝ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) (τ : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.SelfForce.jerk
      (GeneralRelativity.Metrics.Spherical.toCoordinateMetric
        (GeneralRelativity.Metrics.Spherical.schwarzschild M))
      (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x)
      (fun x_1 => PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x) τ i =
    if i = Sum.inl 0 then
      (M / GeneralRelativity.Metrics.Spherical.radius x ^ 2) ^ 2 /
        PhyslibElectromagnetism.Curved.SelfForce.Static.lapse M x ^ 3
    else 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.local_zero`

The projected jerk and Ricci terms both vanish. The Ricci proof
only needs the off-diagonal components already verified in Physlib.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.local_zero {M : ℝ} {x : SpaceTime} (q : ℝ)
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) (τ : ℝ) :
  have C :=
    GeneralRelativity.Metrics.Spherical.toCoordinateMetric
      (GeneralRelativity.Metrics.Spherical.schwarzschild M);
  PhyslibElectromagnetism.Curved.SelfForce.localPart q
      (C.gComp (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
      (C.ricciComp (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
      (PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x)
      (PhyslibElectromagnetism.Curved.SelfForce.jerk C
        (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x)
        (fun x_1 => PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x) τ) =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.measured`

Physical radial component in the static orthonormal frame at proper
time τ. This includes the local terms before their cancellation.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Static.measured (M q : ℝ)
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (x : SpaceTime) (τ : ℝ) : ℝ
```

Definition:

```lean
def measured (M q : ℝ) (K : Kernel) (x : SpaceTime 3) (τ : ℝ) :=
  lapse M x * reaction (toCoordinateMetric (schwarzschild M)) q K
    (line M x) (fun _ => observer M x) τ R₁
```

### `PhyslibElectromagnetism.Curved.SelfForce.Static.measured_eq`

For a dominated history kernel the measured force is purely the
past integral of its radial electric component, multiplied by q².

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.measured_eq {M : ℝ} {x : SpaceTime} (q : ℝ)
  (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) {τ : ℝ}
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel}
  (hd :
    PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ
      (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)) :
  PhyslibElectromagnetism.Curved.SelfForce.Static.measured M q K x τ =
    q ^ 2 *
      ∫ (s : ℝ) in Set.Iio τ,
        PhyslibElectromagnetism.Curved.field (fun y => K y s)
          (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ) (Sum.inr 0) (Sum.inl 0)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`
- `hd : PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.compatible_iff`

For a charged static particle, agreement of the curved reaction
law with the independent neutral-hole electrostatic limit is equivalent
to a specific nonzero history integral. In particular, setting the
history term to zero cannot reproduce this field.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.compatible_iff {M : ℝ} {x : SpaceTime} {q : ℝ}
  (hq : q ≠ 0) (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) {τ : ℝ}
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel}
  (hd :
    PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ
      (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)) :
  Filter.Tendsto
      (PhyslibElectromagnetism.Curved.Copson.average M
        (GeneralRelativity.Metrics.Spherical.radius x) q M)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (PhyslibElectromagnetism.Curved.SelfForce.Static.measured M q K x τ)) ↔
    ∫ (s : ℝ) in Set.Iio τ,
        PhyslibElectromagnetism.Curved.field (fun y => K y s)
          (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ) (Sum.inr 0) (Sum.inl 0) =
      M / GeneralRelativity.Metrics.Spherical.radius x ^ 3
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`
- `hd : PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)`

### `PhyslibElectromagnetism.Curved.SelfForce.Static.local_insufficient`

No history-free prescription using just the projected local terms
agrees with the radial force limit for a charged static source.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.local_insufficient {M : ℝ} {x : SpaceTime} {q : ℝ}
  (hq : q ≠ 0) (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x) (τ : ℝ) :
  have C :=
    GeneralRelativity.Metrics.Spherical.toCoordinateMetric
      (GeneralRelativity.Metrics.Spherical.schwarzschild M);
  ¬Filter.Tendsto
      (PhyslibElectromagnetism.Curved.Copson.average M
        (GeneralRelativity.Metrics.Spherical.radius x) q M)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (PhyslibElectromagnetism.Curved.SelfForce.Static.lapse M x *
          PhyslibElectromagnetism.Curved.SelfForce.localPart q
            (C.gComp (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
            (C.ricciComp (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
            (PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x)
            (PhyslibElectromagnetism.Curved.SelfForce.jerk C
              (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x)
              (fun x_1 => PhyslibElectromagnetism.Curved.SelfForce.Static.observer M x) τ)
            (Sum.inr 0)))
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`
