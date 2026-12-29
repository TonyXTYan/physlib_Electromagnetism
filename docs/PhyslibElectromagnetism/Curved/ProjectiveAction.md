# The projective freedom of Einstein–Maxwell gravity

Module `PhyslibElectromagnetism.Curved.ProjectiveAction`, source [`PhyslibElectromagnetism/Curved/ProjectiveAction.lean`](../../../PhyslibElectromagnetism/Curved/ProjectiveAction.lean).

In the first-order formulation the affine connection enters through
gⁱʲ Ricᵢⱼ. Adding a projective one-form changes Ricci by its exterior
derivative and leaves the contraction unchanged. This cancellation
persists along the whole metric and connection test path, so the
stationary points are exactly the Einstein–Maxwell metrics with an
arbitrary projective shift of their Levi-Civita connection.
The two-form is held fixed and does not couple to the affine connection.

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.project`

Add the identity endomorphism multiplied by the one-form V.
In components (Γ′)ᵏᵢⱼ = Γᵏᵢⱼ + δᵏⱼ Vᵢ.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.project
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (V : SpaceTime → PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Gravity.Connection
```

Definition:

```lean
def project (Γ : Connection) (V : SpaceTime 3 → Form) : Connection :=
  fun y => Γ y + shift (V y)
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.ricci_project`

The projective change in Ricci is precisely the exterior derivative
dV. In particular it is antisymmetric, even for a background with torsion.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.ricci_project {x : SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {V : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (hg : ∀ (a b c : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => Γ y a b c) x)
  (hv : ∀ (b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => V y b) x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.ricci
      (PhyslibElectromagnetism.Curved.Gravity.Palatini.project Γ V) x i j =
    PhyslibElectromagnetism.Curved.Gravity.ricci Γ x i j +
      PhyslibElectromagnetism.Curved.field V x i j
```

Hypotheses:

- `hg : ∀ (a b c : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => Γ y a b c) x`
- `hv : ∀ (b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => V y b) x`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.scalar_project`

The Ricci scalar is insensitive to the projective one-form.
Only symmetry of the contracting array is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.scalar_project {x : SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {V : SpaceTime → PhyslibElectromagnetism.Curved.Form} (B : PhyslibElectromagnetism.Curved.Tensor)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), B i j = B j i)
  (hg : ∀ (a b c : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => Γ y a b c) x)
  (hv : ∀ (b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => V y b) x) :
  PhyslibElectromagnetism.Curved.Gravity.pair B
      (PhyslibElectromagnetism.Curved.Gravity.ricci
        (PhyslibElectromagnetism.Curved.Gravity.Palatini.project Γ V) x) =
    PhyslibElectromagnetism.Curved.Gravity.pair B (PhyslibElectromagnetism.Curved.Gravity.ricci Γ x)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), B i j = B j i`
- `hg : ∀ (a b c : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => Γ y a b c) x`
- `hv : ∀ (b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => V y b) x`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.smooth_project`

Smooth projective shifts preserve the regularity required of the
connection on the open patch.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.smooth_project {U : Set SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {V : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U)
  (hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth
    (PhyslibElectromagnetism.Curved.Gravity.Palatini.project Γ V) U
```

Hypotheses:

- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom_unique`

Each component of the free covector is determined by Γ and the
metric. The freedom concerns the choice of stationary connection.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom_unique
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {V : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (eq : Γ x = PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V x) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom C Γ x = V x
```

Hypotheses:

- `eq : Γ x = PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V x`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.action_project`

The whole finite test path has the same action as its Levi-Civita
counterpart. The metric perturbation preserves symmetry for every s.
No restriction on the connection perturbation is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.action_project
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U K : Set SpaceTime} {u : SpaceTime → ℝ}
  {Γ L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  {V : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L)
  (eq : ∀ y ∈ U, Γ y = PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V y)
  (hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y)
  (Λ : ℝ) (v : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.actionAt C Λ F Γ K v u L =
    PhyslibElectromagnetism.Curved.Gravity.action C Λ F K v u L
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`
- `eq : ∀ y ∈ U, Γ y = PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V y`
- `hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint`

Simultaneous stationarity of the metric and affine connection
with the electromagnetic two-form held fixed.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint (C : GeneralRelativity.CoordinateMetric)
  (Λ : ℝ) (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (U : Set SpaceTime)
  (allowed : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots → Prop) : Prop
```

Definition:

```lean
def Joint (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (U : Set (SpaceTime 3)) (allowed : Slots → Prop) : Prop :=
  ∀ K v u L, Test U K u L → (∀ y, allowed (L y)) →
    HasDerivAt (actionAt C Λ F Γ K v u L) 0 0
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein`

The Einstein equation with electromagnetic stress on the open chart.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein (C : GeneralRelativity.CoordinateMetric)
  (Λ : ℝ) (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (U : Set SpaceTime) : Prop
```

Definition:

```lean
def Einstein (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop :=
  ∀ y ∈ U, ∀ i j, C.einsteinComp y i j + Λ * C.gComp y i j =
    8 * Real.pi * stress (C.gComp y) (C.ginvComp y) (F y) i j
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint.critical`

Every pure connection variation is among the simultaneous tests.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint.critical
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection} {Λ : ℝ}
  {allowed : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots → Prop}
  (hs : PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint C Λ F Γ U allowed) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U allowed
```

Hypotheses:

- `hs : PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint C Λ F Γ U allowed`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_iff`

Full classification with torsion allowed. The Euler equations
are exactly Einstein's equation and a Levi-Civita connection shifted
by a C¹ covector. The latter is unique once Γ is specified.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_iff {C : GeneralRelativity.CoordinateMetric}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U : Set SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (Λ : ℝ) :
  (PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint C Λ F Γ U fun x => True) ↔
    PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein C Λ F U ∧
      ∀ y ∈ U,
        Γ y =
          PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel
            (PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom C Γ) y
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_project`

Every C¹ covector gives a stationary connection on an Einstein
background. Its exterior derivative need not vanish.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_project
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {V : SpaceTime → PhyslibElectromagnetism.Curved.Form} {Λ : ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (he : PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein C Λ F U)
  (hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint C Λ F
    (PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V) U fun x => True
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `he : PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein C Λ F U`
- `hv : ∀ y ∈ U, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun z => V z i) y`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_symmetric_iff`

With torsion excluded from both fields and variations, the
Levi-Civita connection is unique. No independent condition of metric
compatibility is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.joint_symmetric_iff
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (Λ : ℝ)
  (sym : ∀ y ∈ U, PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint C Λ F Γ U
      PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree ↔
    PhyslibElectromagnetism.Curved.Gravity.Palatini.Einstein C Λ F U ∧
      ∀ y ∈ U, Γ y = C.christoffel y
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `sym : ∀ y ∈ U, PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace`

Trace of the torsion tensor with the last covariant index contracted.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace
  (A : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def torsionTrace (A : Slots) (i : Idx) : ℝ := ∑ j, (A j i j - A j j i)
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace_project`

The projective mode is precisely one third of the torsion trace
in four dimensions.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace_project
  (C : GeneralRelativity.CoordinateMetric) (V : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (x : SpaceTime) (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace
      (PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V x) i =
    3 * V x i
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative`

Covariant derivative of the metric in the given affine connection.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative
  (C : GeneralRelativity.CoordinateMetric) (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (x : SpaceTime) (k i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def metricDerivative (C : CoordinateMetric 3) (Γ : Connection) (x : SpaceTime 3)
    (k i j : Idx) :=
  ∂_ k (fun y => C.gComp y i j) x -
    ((∑ a, Γ x a k i * C.gComp x a j) + ∑ a, Γ x a k j * C.gComp x i a)
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative_project`

Projective nonmetricity has only a pure trace component.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative_project
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (V : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative C
      (PhyslibElectromagnetism.Curved.Gravity.Palatini.project C.christoffel V) x k i j =
    -2 * V x k * C.gComp x i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.unique_at`

Under unrestricted stationarity, vanishing torsion trace or
metric compatibility separately fix the projective freedom. Either
condition determines the Levi-Civita connection.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.unique_at {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U : Set SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection} {Λ : ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U)
  (hs : PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U fun x => True)
  (hx : x ∈ U)
  (gauge :
    (∀ (i : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace (Γ x) i = 0) ∨
      ∀ (k i j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative C Γ x k i j = 0) :
  Γ x = C.christoffel x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `hs : PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U fun x => True`
- `hx : x ∈ U`
- `gauge : (∀ (i : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.Gravity.Palatini.torsionTrace (Γ x) i = 0) ∨ ∀ (k i j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.Gravity.Palatini.metricDerivative C Γ x k i j = 0`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.nonunique`

Unrestricted stationarity really does admit torsion. On every
nonempty regular patch, the shift by dt + t dx gives a stationary
connection distinct from Levi-Civita. Even their Ricci tensors differ,
since the one-form is not closed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.nonunique {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U : Set SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U) (Λ : ℝ) (hx : x ∈ U) :
  ∃ Γ,
    PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U ∧
      (PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U fun x => True) ∧
        Γ x ≠ C.christoffel x ∧
          ¬PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ x) ∧
            PhyslibElectromagnetism.Curved.Gravity.ricci Γ x ≠
              PhyslibElectromagnetism.Curved.Gravity.ricci C.christoffel x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hx : x ∈ U`
