# The interior history term as a Maxwell field

Module `PhyslibElectromagnetism.Curved.TailField`, source [`PhyslibElectromagnetism/Curved/TailField.lean`](../../../PhyslibElectromagnetism/Curved/TailField.lean).

Hold the worldline and proper-time cut t fixed when varying the field
point x. The input kernel is the smooth interior potential per unit
charge, already contracted with the velocity at the source point.
For a retarded electromagnetic Green bitensor this is
Kⱼ(x,s) = Gⱼₖ′(x,y(s)) uᵏ′(s). No existence or field equation for the
Green bitensor is assumed by the calculus below.

Integrable domination of the field-point derivative justifies taking
the exterior derivative inside the past integral. The source endpoint
is excluded. There is no light-cone boundary variation in this term.
The charge enters twice, once at emission and once in the Lorentz force.

### `PhyslibElectromagnetism.Curved.SelfForce.Kernel`

A source-contracted interior potential as a function of the field
point and past proper time.

```lean
abbrev PhyslibElectromagnetism.Curved.SelfForce.Kernel : Type
```

Definition:

```lean
abbrev Kernel := SpaceTime 3 → ℝ → Form
```

### `PhyslibElectromagnetism.Curved.SelfForce.history`

History potential for a fixed proper-time cut, per unit charge.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.history
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (t : ℝ) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def history (K : Kernel) (t : ℝ) (x : SpaceTime 3) (j : Idx) :=
  ∫ s in Iio t, K x s j
```

### `PhyslibElectromagnetism.Curved.SelfForce.tail`

Lorentz force covector of the interior history field.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.tail (q : ℝ)
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (t : ℝ) (x : SpaceTime)
  (u : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def tail (q : ℝ) (K : Kernel) (t : ℝ) (x : SpaceTime 3) (u : Form) (i : Idx) :=
  q^2 * contract u (field (history K t) x i)
```

### `PhyslibElectromagnetism.Curved.SelfForce.gradient`

Fréchet derivative in the field point.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.gradient
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (j : PhyslibElectromagnetism.Curved.Idx)
  (x : SpaceTime) (s : ℝ) : SpaceTime →L[ℝ] ℝ
```

Definition:

```lean
def gradient (K : Kernel) (j : Idx) (x : SpaceTime 3) (s : ℝ) :=
  fderiv ℝ (fun y => K y s j) x
```

### `PhyslibElectromagnetism.Curved.SelfForce.Dominated`

Absolute convergence of each history potential at x and a common
integrable bound for its spatial and temporal derivatives nearby.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.Dominated
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (t : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def Dominated (K : Kernel) (t : ℝ) (x : SpaceTime 3) : Prop :=
  let μ := volume.restrict (Iio t)
  ∀ j, Integrable (fun s => K x s j) μ ∧
    (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun s => K y s j) μ) ∧
    AEStronglyMeasurable (gradient K j x) μ ∧
    ∃ U ∈ 𝓝 x, ∃ B : ℝ → ℝ, Integrable B μ ∧
      ∀ᵐ s ∂μ, ∀ y ∈ U, DifferentiableAt ℝ (fun z => K z s j) y ∧
        ‖gradient K j y s‖ ≤ B s
```

### `PhyslibElectromagnetism.Curved.SelfForce.history_derivative`

Differentiation under the history integral in each coordinate
direction, including integrability of the derivative.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.history_derivative
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel} {x : SpaceTime} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  have d := fun s => SpaceTime.deriv i (fun y => K y s j) x;
  MeasureTheory.IntegrableOn d (Set.Iio t) MeasureTheory.volume ∧
    SpaceTime.deriv i (fun y => PhyslibElectromagnetism.Curved.SelfForce.history K t y j) x =
      ∫ (s : ℝ) in Set.Iio t, d s
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x`

### `PhyslibElectromagnetism.Curved.SelfForce.history_field`

The history field is the past integral of the antisymmetrised
field-point derivative, including its physical sign.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.history_field
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel} {x : SpaceTime} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.SelfForce.history K t) x i
      j =
    ∫ (s : ℝ) in Set.Iio t, PhyslibElectromagnetism.Curved.field (fun y => K y s) x i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x`

### `PhyslibElectromagnetism.Curved.SelfForce.tail_eq`

Integral representation of the tail force.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.tail_eq
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel} {x : SpaceTime} {t : ℝ} (q : ℝ)
  (h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x)
  (u : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.SelfForce.tail q K t x u i =
    q ^ 2 *
      ∫ (s : ℝ) in Set.Iio t,
        PhyslibElectromagnetism.Curved.Charged.contract u
          (PhyslibElectromagnetism.Curved.field (fun y => K y s) x i)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Dominated K t x`

### `PhyslibElectromagnetism.Curved.SelfForce.causal`

The force depends only on the interior past. Changing the kernel
at coincidence or in the future leaves it invariant.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.causal
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel} {x : SpaceTime} {t : ℝ}
  {L : PhyslibElectromagnetism.Curved.SelfForce.Kernel} (q : ℝ)
  (u : PhyslibElectromagnetism.Curved.Form) (h : ∀ (y : SpaceTime), ∀ s < t, K y s = L y s) :
  PhyslibElectromagnetism.Curved.SelfForce.tail q K t x u =
    PhyslibElectromagnetism.Curved.SelfForce.tail q L t x u
```

Hypotheses:

- `h : ∀ (y : SpaceTime), ∀ s < t, K y s = L y s`

### `PhyslibElectromagnetism.Curved.SelfForce.tail_orthogonal`

The history term is orthogonal to the velocity by antisymmetry.
This uses the same contraction as the charged-particle action.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.tail_orthogonal (q : ℝ)
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (t : ℝ) (x : SpaceTime)
  (u : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.contract u
      (PhyslibElectromagnetism.Curved.SelfForce.tail q K t x u) =
    0
```
