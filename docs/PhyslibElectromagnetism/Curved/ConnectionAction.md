# Palatini variation at an arbitrary affine connection

Module `PhyslibElectromagnetism.Curved.ConnectionAction`, source [`PhyslibElectromagnetism/Curved/ConnectionAction.lean`](../../../PhyslibElectromagnetism/Curved/ConnectionAction.lean).

We allow torsion, with Physlib's derivative index first in Γᵏᵢⱼ.
The metric enters the action through its inverse and the determinant.
The Maxwell field is a fixed two-form independent of the connection.

Subtract the variation at the Levi-Civita connection, whose boundary
term integrates to zero for compact tests by Curved.CoupledAction.
An exact finite-parameter identity leaves the bilinear term from the
quadratic products in Ricci. Localisation by smooth tests determines
its pointwise kernel. Conventions are (−,+,+,+), G = c = 1 and
Gaussian electromagnetic units.

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth`

The connection components are C¹ on the patch. No symmetry or
metric compatibility is imposed.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (U : Set SpaceTime) : Prop
```

Definition:

```lean
def Smooth (Γ : Connection) (U : Set (SpaceTime 3)) : Prop :=
  ∀ x ∈ U, ∀ i j k, ContDiffAt ℝ 1 (fun y => Γ y i j k) x
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.actionAt`

The coupled action at Γ + sL with the metric varied in the
direction u v ⊗ v. The integral includes the volume density.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.actionAt (C : GeneralRelativity.CoordinateMetric)
  (Λ : ℝ) (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (K : Set SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) (u : SpaceTime → ℝ)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection) (s : ℝ) : ℝ
```

Definition:

```lean
def actionAt (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (K : Set (SpaceTime 3)) (v : Form) (u : SpaceTime 3 → ℝ)
    (L : Connection) (s : ℝ) :=
  ∫ x in K, coupled Λ (metricPath (C.ginvComp x) v (u x) s)
    (ricci (Γ + s • L) x) (F x)
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.bulk`

The first variation at fixed metric, with the constant factor
1/(16π) omitted. It pairs a direction with the connection difference.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.bulk (C : GeneralRelativity.CoordinateMetric)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (x : SpaceTime)
  (D : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots) : ℝ
```

Definition:

```lean
def bulk (C : CoordinateMetric 3) (Γ : Connection) (x : SpaceTime 3) (D : Slots) :=
  weight C x * cross (C.ginvComp x) (Γ x - C.christoffel x) D
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.smooth_christoffel`

C² regularity of the metric ensures the needed C¹ regularity of
the Levi-Civita connection.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.smooth_christoffel
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth C.christoffel U
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth.add_test`

Adding a constant multiple of a test tensor preserves regularity.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth.add_test {U K : Set SpaceTime}
  {u : SpaceTime → ℝ} {Γ L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L) (s : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth (Γ + s • L) U
```

Hypotheses:

- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.connection_variation`

Actual compactly tested derivative at an arbitrary connection.
The spacetime derivative terms integrate away by subtracting the
Levi-Civita calculation. No field equation is assumed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.connection_variation
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U K : Set SpaceTime} {Γ L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K 0 L) (Λ : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Gravity.Palatini.actionAt C Λ F Γ K 0 0 L)
    ((∫ (x : SpaceTime) in K, PhyslibElectromagnetism.Curved.Gravity.Palatini.bulk C Γ x (L x)) /
      (16 * Real.pi))
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K 0 L`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical`

Stationarity for compact changes of the connection at fixed
metric. The predicate selects all directions or only symmetric ones.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical (C : GeneralRelativity.CoordinateMetric)
  (Λ : ℝ) (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (U : Set SpaceTime)
  (allowed : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots → Prop) : Prop
```

Definition:

```lean
def Critical (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (U : Set (SpaceTime 3)) (allowed : Slots → Prop) : Prop :=
  ∀ K L, Test U K 0 L → (∀ y, allowed (L y)) → HasDerivAt (actionAt C Λ F Γ K 0 0 L) 0 0
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff`

The fundamental lemma turns compact stationarity into a pointwise
condition. It suffices that admissible directions are closed under
multiplication by a scalar.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (Λ : ℝ)
  (allowed : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots → Prop)
  (sc :
    ∀ (s : ℝ) (D : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots),
      allowed D → allowed (s • D)) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U allowed ↔
    ∀ x ∈ U,
      ∀ (D : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots),
        allowed D →
          PhyslibElectromagnetism.Curved.Gravity.Palatini.cross (C.ginvComp x)
              (Γ x - C.christoffel x) D =
            0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `sc : ∀ (s : ℝ) (D : PhyslibElectromagnetism.Curved.Gravity.Palatini.Slots), allowed D → allowed (s • D)`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom`

The covector left undetermined by the action, extracted from a
fixed diagonal entry of the connection difference.

```lean
def PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom (C : GeneralRelativity.CoordinateMetric)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection) (y : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def freedom (C : CoordinateMetric 3) (Γ : Connection) (y : SpaceTime 3) (i : Idx) :=
  Γ y (Sum.inl 0) i (Sum.inl 0) - C.christoffel y (Sum.inl 0) i (Sum.inl 0)
```

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom_smooth`

The projective covector has the same C¹ regularity as the
connections.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom_smooth
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U : Set SpaceTime}
  {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (hx : x ∈ U)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  ContDiffAt ℝ 1 (fun y => PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom C Γ y i) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `hx : x ∈ U`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff_projective`

An unrestricted stationary connection differs from Levi-Civita
exactly by a projective shift. This also gives a canonical choice of
the unique covector producing the difference.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff_projective
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (Λ : ℝ) :
  (PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U fun x => True) ↔
    ∀ x ∈ U,
      Γ x =
        C.christoffel x +
          PhyslibElectromagnetism.Curved.Gravity.Palatini.shift
            (PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom C Γ x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`

### `PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff_leviCivita`

When Γ is torsion free, stationarity under just the symmetric
connection perturbations characterises the Levi-Civita connection.
The equality is on the regular patch.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Palatini.critical_iff_leviCivita
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U : Set SpaceTime} {Γ : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U) (Λ : ℝ)
  (sym : ∀ y ∈ U, PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Critical C Λ F Γ U
      PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree ↔
    ∀ y ∈ U, Γ y = C.christoffel y
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ U`
- `sym : ∀ y ∈ U, PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)`
