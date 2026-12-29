# Einstein–Maxwell stationarity for compact tests

Module `PhyslibElectromagnetism.Curved.CoupledAction`, source [`PhyslibElectromagnetism/Curved/CoupledAction.lean`](../../../PhyslibElectromagnetism/Curved/CoupledAction.lean).

We integrate the Einstein–Hilbert and Maxwell densities over any compact
region containing the supports of the tests. The electromagnetic two-form
is held fixed in this variation. The separate potential variation is
proved in Curved.Action. A compactness argument justifies differentiation
under the integral, including the inverse determinant. The fundamental
lemma and polarisation of rank-one tests then recover all sixteen entries.

This is the first-order formulation evaluated at the Levi-Civita
connection of Physlib's chart. We establish stationarity under arbitrary
connection perturbations there. No uniqueness statement about stationary
connections is made.

### `PhyslibElectromagnetism.Curved.Gravity.density`

The actual density at parameter s. The metric direction is u v ⊗ v
and the connection perturbation is an independent array L.

```lean
def PhyslibElectromagnetism.Curved.Gravity.density (C : GeneralRelativity.CoordinateMetric) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (v : PhyslibElectromagnetism.Curved.Form)
  (u : SpaceTime → ℝ) (L : PhyslibElectromagnetism.Curved.Gravity.Connection) (s : ℝ)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def density (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (v : Form) (u : SpaceTime 3 → ℝ) (L : Connection) (s : ℝ) (x : SpaceTime 3) :=
  coupled Λ (metricPath (C.ginvComp x) v (u x) s) (ricci (C.christoffel + s • L) x) (F x)
```

### `PhyslibElectromagnetism.Curved.Gravity.action`

Local action over K, with the volume factor included in the density.

```lean
def PhyslibElectromagnetism.Curved.Gravity.action (C : GeneralRelativity.CoordinateMetric) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (K : Set SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) (u : SpaceTime → ℝ)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection) (s : ℝ) : ℝ
```

Definition:

```lean
def action (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (K : Set (SpaceTime 3)) (v : Form) (u : SpaceTime 3 → ℝ) (L : Connection) (s : ℝ) :=
  ∫ x in K, density C Λ F v u L s x
```

### `PhyslibElectromagnetism.Curved.Gravity.stationary`

Stationarity at the Levi-Civita connection under compactly
supported simultaneous variations of the inverse metric and connection.

```lean
def PhyslibElectromagnetism.Curved.Gravity.stationary (C : GeneralRelativity.CoordinateMetric) (Λ : ℝ)
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (U : Set SpaceTime) : Prop
```

Definition:

```lean
def stationary (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop :=
  ∀ K v u L, Test U K u L → HasDerivAt (action C Λ F K v u L) 0 0
```

### `PhyslibElectromagnetism.Curved.Gravity.density_neighbourhood`

A common regular parameter interval exists on every compact test
region. No smallness of the direction or global lower determinant bound
is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.density_neighbourhood
  {C : GeneralRelativity.CoordinateMetric} {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {U K : Set SpaceTime} {u : SpaceTime → ℝ} {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L) (Λ : ℝ)
  (v : PhyslibElectromagnetism.Curved.Form) :
  ∃ W,
    IsOpen W ∧
      (∀ x ∈ K, (0, x) ∈ W) ∧
        PhyslibElectromagnetism.Curved.Gravity.Parametric W
          (PhyslibElectromagnetism.Curved.Gravity.density C Λ F v u L)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`

### `PhyslibElectromagnetism.Curved.Gravity.variation`

First variation of the integrated Einstein–Hilbert and Maxwell
action. The connection term disappears by the compact support argument.
The sign and factor 8π in the remaining bulk term come from the two
densities, independently of any Einstein equation.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.variation {C : GeneralRelativity.CoordinateMetric}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U K : Set SpaceTime} {u : SpaceTime → ℝ}
  {L : PhyslibElectromagnetism.Curved.Gravity.Connection}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U)
  (t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L) (Λ : ℝ)
  (v : PhyslibElectromagnetism.Curved.Form) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Gravity.action C Λ F K v u L)
    ((∫ (x : SpaceTime),
        u x *
          (PhyslibElectromagnetism.Curved.Gravity.weight C x *
            PhyslibElectromagnetism.Curved.quadratic v
              (PhyslibElectromagnetism.Curved.Gravity.residual C Λ F x))) /
      (16 * Real.pi))
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
- `t : PhyslibElectromagnetism.Curved.Gravity.Test U K u L`

### `PhyslibElectromagnetism.Curved.Gravity.quadratic_ext`

Polarisation recovers every component of a symmetric tensor from
its rank-one tests, including the off-diagonal entries.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.quadratic_ext {A : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), A i j = A j i)
  (hq :
    ∀ (v : PhyslibElectromagnetism.Curved.Form), PhyslibElectromagnetism.Curved.quadratic v A = 0)
  (i j : PhyslibElectromagnetism.Curved.Idx) : A i j = 0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), A i j = A j i`
- `hq : ∀ (v : PhyslibElectromagnetism.Curved.Form), PhyslibElectromagnetism.Curved.quadratic v A = 0`

### `PhyslibElectromagnetism.Curved.Gravity.stationary_iff`

On every regular patch stationarity under the compact metric
and connection tests is equivalent to G + Λg = 8π T. The forward
implication uses arbitrary smooth scalar test functions in the open
patch. The converse includes every compact C¹ connection perturbation.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.stationary_iff {C : GeneralRelativity.CoordinateMetric}
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {U : Set SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U) (Λ : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.stationary C Λ F U ↔
    ∀ x ∈ U,
      ∀ (i j : Fin 1 ⊕ Fin 3),
        C.einsteinComp x i j + Λ * C.gComp x i j =
          8 * Real.pi * PhyslibElectromagnetism.Curved.stress (C.gComp x) (C.ginvComp x) (F x) i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Patch C F U`
