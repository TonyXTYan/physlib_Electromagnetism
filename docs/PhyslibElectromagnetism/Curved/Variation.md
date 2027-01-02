# Exterior calculus and the first variation of Maxwell's Lagrangian

Module `PhyslibElectromagnetism.Curved.Variation`, source [`PhyslibElectromagnetism/Curved/Variation.lean`](../../../PhyslibElectromagnetism/Curved/Variation.lean).

The quadratic contraction includes both orders of each antisymmetric pair.
The test covector is varied in one component at a time. At fixed geometry
we keep the term of order two exactly, so differentiating the integrated
action will require no uniform remainder assumption.

### `PhyslibElectromagnetism.Curved.gauge`

Adding the gradient of a locally C² scalar leaves dA unchanged wherever
the components of A are differentiable.

```lean
theorem PhyslibElectromagnetism.Curved.gauge {A : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  {x : SpaceTime} {χ : SpaceTime → ℝ} (hχ : ContDiffAt ℝ 2 χ x)
  (hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => A y i) x) :
  PhyslibElectromagnetism.Curved.field (fun y i => A y i + SpaceTime.deriv i χ y) x =
    PhyslibElectromagnetism.Curved.field A x
```

Hypotheses:

- `hχ : ContDiffAt ℝ 2 χ x`
- `hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => A y i) x`

### `PhyslibElectromagnetism.Curved.bianchi`

The homogeneous Maxwell equation follows from a locally C² potential
without a hypothesis on the metric.

```lean
theorem PhyslibElectromagnetism.Curved.bianchi {A : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  {x : SpaceTime}
  (hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x) :
  PhyslibElectromagnetism.Curved.closed (PhyslibElectromagnetism.Curved.field A) x
```

Hypotheses:

- `hA : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`

### `PhyslibElectromagnetism.Curved.wedge`

Field change from varying only component j of the potential, with
p the coordinate gradient of the test scalar.

```lean
def PhyslibElectromagnetism.Curved.wedge (j : PhyslibElectromagnetism.Curved.Idx)
  (p : PhyslibElectromagnetism.Curved.Form) : PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def wedge (j : Idx) (p : Form) : Tensor :=
  curl (fun a b => if b = j then p a else 0)
```

### `PhyslibElectromagnetism.Curved.lagrangian`

Gaussian Maxwell action density including +JⁱAᵢ. The supplied J·A is
a scalar and w is the metric volume factor in the chosen chart.

```lean
def PhyslibElectromagnetism.Curved.lagrangian (w : ℝ) (gi F : PhyslibElectromagnetism.Curved.Tensor)
  (JA : ℝ) : ℝ
```

Definition:

```lean
def lagrangian (w : ℝ) (gi F : Tensor) (JA : ℝ) : ℝ :=
  w * (JA - invariant gi F / (16 * Real.pi))
```

### `PhyslibElectromagnetism.Curved.lagrangian_change`

Exact finite perturbation of the action density. F is antisymmetric,
the inverse metric symmetric and J fixed. The test scalar has value u and
gradient p at the event.

```lean
theorem PhyslibElectromagnetism.Curved.lagrangian_change (w : ℝ)
  (gi F : PhyslibElectromagnetism.Curved.Tensor)
  (hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), gi i j = gi j i)
  (hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (j : PhyslibElectromagnetism.Curved.Idx) (p : PhyslibElectromagnetism.Curved.Form)
  (u JA J s : ℝ) :
  PhyslibElectromagnetism.Curved.lagrangian w gi
        (fun a b => F a b + s * PhyslibElectromagnetism.Curved.wedge j p a b) (JA + s * J * u) -
      PhyslibElectromagnetism.Curved.lagrangian w gi F JA =
    s *
        (w * J * u -
          (∑ i, w * PhyslibElectromagnetism.Curved.raise gi F i j * p i) / (4 * Real.pi)) +
      s ^ 2 *
        PhyslibElectromagnetism.Curved.lagrangian w gi (PhyslibElectromagnetism.Curved.wedge j p) 0
```

Hypotheses:

- `hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), gi i j = gi j i`
- `hf : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
