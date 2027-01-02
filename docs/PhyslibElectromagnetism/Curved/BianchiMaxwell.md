# Maxwell evolution and compact stationarity on the Bianchi I chart

Module `PhyslibElectromagnetism.Curved.BianchiMaxwell`, source [`PhyslibElectromagnetism/Curved/BianchiMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/BianchiMaxwell.lean).

The homogeneous equation dF = 0 gives flux freezing for a field aligned
with the symmetry axis. For constant coordinate flux m the two-form
is obtained from A = m x dy, which also solves the source-free Maxwell
equation. Matter is neutral and comoving, the electric field is zero,
and the anisotropic Maxwell stress gravitates.

### `PhyslibElectromagnetism.Curved.Bianchi.induction_iff`

The homogeneous Maxwell equation is equivalent to the axial
induction equation, using only the scale-factor kinematics.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.induction_iff
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0)))
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) :
  PhyslibElectromagnetism.Curved.closed
      (fun y => PhyslibElectromagnetism.Curved.Bianchi.magnetic (f (y.val 3 (Sum.inl 0)))) z ↔
    v 6 = -2 * f (z.val 3 (Sum.inl 0)) 2 * f (z.val 3 (Sum.inl 0)) 6
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `hk : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.potential`

A linear potential for any prescribed constant magnetic flux.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.potential (m : ℝ) (z : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (m : ℝ) (z : SpaceTime 3) (i : Idx) :=
  if i = Y₂ then m * z X₁ else 0
```

### `PhyslibElectromagnetism.Curved.Bianchi.smooth_potential`

The linear potential is C² on spacetime.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.smooth_potential (m : ℝ) (z : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  ContDiffAt ℝ 2 (fun y => PhyslibElectromagnetism.Curved.Bianchi.potential m y i) z
```

### `PhyslibElectromagnetism.Curved.Bianchi.field_eq`

Exterior differentiation gives the axial two-form.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.field_eq (m : ℝ) (z : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m) z i j =
    m * PhyslibElectromagnetism.Curved.Bianchi.axial i j
```

### `PhyslibElectromagnetism.Curved.Bianchi.density`

Contravariant field density for constant coordinate flux m.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.density
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))) (m : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.flux
      (PhyslibElectromagnetism.Curved.Gravity.weight
        (PhyslibElectromagnetism.Curved.Bianchi.chart f))
      (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m)) z
      i j =
    m * f (z.val 3 (Sum.inl 0)) 1 / f (z.val 3 (Sum.inl 0)) 0 ^ 2 *
      PhyslibElectromagnetism.Curved.Bianchi.axial i j
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`

### `PhyslibElectromagnetism.Curved.Bianchi.source_free`

All source-free divergence equations hold at every regular event,
even when the two expansion rates differ.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.source_free
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (hf : DifferentiableAt ℝ f (z.val 3 (Sum.inl 0))) (m : ℝ)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.divergence
      (PhyslibElectromagnetism.Curved.flux
        (PhyslibElectromagnetism.Curved.Gravity.weight
          (PhyslibElectromagnetism.Curved.Bianchi.chart f))
        (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
        (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m)))
      z j =
    0
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `hf : DifferentiableAt ℝ f (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.patch`

Open region swept out by a proper-time interval.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.patch (a b : ℝ) : Set SpaceTime
```

Definition:

```lean
def patch (a b : ℝ) := {z : SpaceTime 3 | z T₀ ∈ Ioo a b}
```

### `PhyslibElectromagnetism.Curved.Bianchi.action_regular`

Every physical C² path gives regularity for the Maxwell action on
the entire open spacetime patch.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.action_regular
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {a b : ℝ}
  (hp : ∀ t ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Physical (f t))
  (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (m : ℝ) :
  PhyslibElectromagnetism.Curved.RegularAction (PhyslibElectromagnetism.Curved.Bianchi.patch a b)
    (PhyslibElectromagnetism.Curved.Gravity.weight (PhyslibElectromagnetism.Curved.Bianchi.chart f))
    (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m))
    fun x x_1 => 0
```

Hypotheses:

- `hp : ∀ t ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)`
- `hf : ContDiffOn ℝ 2 f (Set.Ioo a b)`

### `PhyslibElectromagnetism.Curved.Bianchi.stationary`

Maxwell stationarity for arbitrary compactly supported tests on
the patch, without a symmetry restriction on the variations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.stationary
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {a b : ℝ}
  (hp : ∀ t ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Physical (f t))
  (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (m : ℝ) :
  PhyslibElectromagnetism.Curved.stationary (PhyslibElectromagnetism.Curved.Bianchi.patch a b)
    (PhyslibElectromagnetism.Curved.Gravity.weight (PhyslibElectromagnetism.Curved.Bianchi.chart f))
    (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m))
    fun x x_1 => 0
```

Hypotheses:

- `hp : ∀ t ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)`
- `hf : ContDiffOn ℝ 2 f (Set.Ioo a b)`
