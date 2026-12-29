# Local exchange of energy and momentum on a curved chart

Module `PhyslibElectromagnetism.Curved.Coupling`, source [`PhyslibElectromagnetism/Curved/Coupling.lean`](../../../PhyslibElectromagnetism/Curved/Coupling.lean).

For signature (−,+,+,+), Gaussian charge and G = c = 1, express the
Levi-Civita work term for symmetric stresses using the inverse metric.
Stationarity of the electromagnetic action then reduces combined
conservation to the sourced matter equations. Conservation itself is
an independent hypothesis, without an assumption of a Killing symmetry.

### `PhyslibElectromagnetism.Curved.Gravity.stressDensity`

The upper-lower coordinate stress density for any covariant stress T.
Its divergence is taken on the first index.

```lean
def PhyslibElectromagnetism.Curved.Gravity.stressDensity (C : GeneralRelativity.CoordinateMetric)
  (T : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def stressDensity (C : CoordinateMetric 3) (T : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) : ℝ :=
  weight C x * ∑ k, C.ginvComp x i k * T x k j
```

### `PhyslibElectromagnetism.Curved.Gravity.transfer`

A coordinate expression for the lower component of ∇ᵢTⁱⱼ, multiplied
by the volume density.

```lean
def PhyslibElectromagnetism.Curved.Gravity.transfer (C : GeneralRelativity.CoordinateMetric)
  (T : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def transfer (C : CoordinateMetric 3) (T : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (j : Idx) : ℝ :=
  divergence (stressDensity C T) x j - weight C x * work C x (T x) j
```

### `PhyslibElectromagnetism.Curved.Gravity.work_connection`

The inverse-metric derivative formula is the Levi-Civita connection
term for any symmetric stress.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.work_connection {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (T : PhyslibElectromagnetism.Curved.Tensor)
  (ht : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), T i j = T j i)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.work C x T j =
    ∑ i, ∑ k, C.christoffel x k j i * ∑ a, C.ginvComp x i a * T a k
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `ht : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), T i j = T j i`

### `PhyslibElectromagnetism.Curved.Gravity.fieldStress`

Covariant Maxwell stress on a spacetime chart.

```lean
def PhyslibElectromagnetism.Curved.Gravity.fieldStress (C : GeneralRelativity.CoordinateMetric)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def fieldStress (C : CoordinateMetric 3) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) := stress (C.gComp x) (C.ginvComp x) (F x)
```

### `PhyslibElectromagnetism.Curved.Gravity.conserved`

Total stress balance at an event. Each divergence uses its own
density, with the electromagnetic one already carrying the Gaussian 4π.

```lean
def PhyslibElectromagnetism.Curved.Gravity.conserved (C : GeneralRelativity.CoordinateMetric)
  (T F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : Prop
```

Definition:

```lean
def conserved (C : CoordinateMetric 3) (T F : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Prop :=
  ∀ j, 4 * Real.pi * transfer C T x j +
    (divergence (fun y => mixed (flux (weight C) C.ginvComp F y) (F y)) x j -
      4 * Real.pi * weight C x * work C x (fieldStress C F x) j) = 0
```

### `PhyslibElectromagnetism.Curved.Gravity.field_density`

The field density used in total balance is the densitised Hilbert
stress with one index raised, including its factor 4π.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.field_density {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.mixed
      (PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Gravity.weight C)
        C.ginvComp F x)
      (F x) i j =
    4 * Real.pi *
      PhyslibElectromagnetism.Curved.Gravity.stressDensity C
        (PhyslibElectromagnetism.Curved.Gravity.fieldStress C F) x i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.conserved_iff`

Stationary Maxwell action turns total stress conservation into the
Lorentz-force equation for matter. This includes non-cyclic components
and an arbitrary time-dependent regular metric.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.conserved_iff {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {A J : SpaceTime → PhyslibElectromagnetism.Curved.Form} {U : Set SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (hr :
    PhyslibElectromagnetism.Curved.RegularAction U (PhyslibElectromagnetism.Curved.Gravity.weight C)
      C.ginvComp (PhyslibElectromagnetism.Curved.field A) J)
  (ha :
    PhyslibElectromagnetism.Curved.stationary U (PhyslibElectromagnetism.Curved.Gravity.weight C)
      C.ginvComp (PhyslibElectromagnetism.Curved.field A) J)
  (hx : x ∈ U) (hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x)
  (T : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Gravity.conserved C T (PhyslibElectromagnetism.Curved.field A) x ↔
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.Gravity.transfer C T x j =
        PhyslibElectromagnetism.Curved.Gravity.weight C x *
          PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x)
            (J x) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hr : PhyslibElectromagnetism.Curved.RegularAction U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `ha : PhyslibElectromagnetism.Curved.stationary U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`
