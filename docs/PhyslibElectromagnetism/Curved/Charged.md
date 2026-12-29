# A charged test particle from the minimally coupled Lagrangian

Module `PhyslibElectromagnetism.Curved.Charged`, source [`PhyslibElectromagnetism/Curved/Charged.lean`](../../../PhyslibElectromagnetism/Curved/Charged.lean).

Use geometric units G = c = 1, signature (−,+,+,+), charge q per unit mass
and an affine parameter (proper time for a unit timelike tangent). We use
Physlib's chart basis and the covector Euler–Lagrange convention of
ClassicalMechanics.EulerLagrange, with local differentiability hypotheses.
The chart need only contain the trajectory. The metric is a symmetric
array, since neither an inverse nor a choice of signature enters the
lower-index calculation. Constant Minkowski components and A = 0 give
straight-line solutions with any constant velocity.

### `PhyslibElectromagnetism.Curved.Charged.pair`

Metric contraction, with both arguments contravariant.

```lean
def PhyslibElectromagnetism.Curved.Charged.pair (g : PhyslibElectromagnetism.Curved.Tensor)
  (u v : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def pair (g : Tensor) (u v : Form) := ∑ i, ∑ j, u i * g i j * v j
```

### `PhyslibElectromagnetism.Curved.Charged.contract`

Covector on a vector, with the vector written first.

```lean
def PhyslibElectromagnetism.Curved.Charged.contract (u p : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def contract (u p : Form) := ∑ i, u i * p i
```

### `PhyslibElectromagnetism.Curved.Charged.lower`

The mechanical momentum covector per unit mass.

```lean
def PhyslibElectromagnetism.Curved.Charged.lower (g : PhyslibElectromagnetism.Curved.Tensor)
  (v : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def lower (g : Tensor) (v : Form) (i : Idx) := ∑ j, g i j * v j
```

### `PhyslibElectromagnetism.Curved.Charged.lagrangian`

Local kinetic and electromagnetic terms, in units of rest energy.

```lean
def PhyslibElectromagnetism.Curved.Charged.lagrangian (q : ℝ)
  (g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def lagrangian (q : ℝ) (g : SpaceTime 3 → Tensor) (A : SpaceTime 3 → Form)
    (x : SpaceTime 3) (v : Form) := (1/2 : ℝ) * pair (g x) v v + q * contract v (A x)
```

### `PhyslibElectromagnetism.Curved.Charged.tangent`

Assemble the chart derivative of a curve from its four components.

```lean
def PhyslibElectromagnetism.Curved.Charged.tangent (u : PhyslibElectromagnetism.Curved.Form) : SpaceTime
```

Definition:

```lean
def tangent (u : Form) : SpaceTime 3 := ∑ i, u i • Lorentz.Vector.basis i
```

### `PhyslibElectromagnetism.Curved.Charged.momentum`

Canonical momentum ∂L/∂vⁱ evaluated as an actual velocity derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.momentum
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (q : ℝ)
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (v : PhyslibElectromagnetism.Curved.Form)
  (i : PhyslibElectromagnetism.Curved.Idx)
  (hs : ∀ (j k : PhyslibElectromagnetism.Curved.Idx), g x j k = g x k j) :
  deriv (fun h => PhyslibElectromagnetism.Curved.Charged.lagrangian q g A x (v + h • Pi.single i 1))
      0 =
    PhyslibElectromagnetism.Curved.Charged.lower (g x) v i + q * A x i
```

Hypotheses:

- `hs : ∀ (j k : PhyslibElectromagnetism.Curved.Idx), g x j k = g x k j`

### `PhyslibElectromagnetism.Curved.Charged.dg`

Derivatives of the covariant metric in one chart direction.

```lean
def PhyslibElectromagnetism.Curved.Charged.dg (g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (x : SpaceTime) (i j k : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def dg (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j k : Idx) :=
  ∂_ i (fun y => g y j k) x
```

### `PhyslibElectromagnetism.Curved.Charged.dA`

Derivatives of the potential in one chart direction.

```lean
def PhyslibElectromagnetism.Curved.Charged.dA (A : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def dA (A : SpaceTime 3 → Form) (x : SpaceTime 3) (i j : Idx) :=
  ∂_ i (fun y => A y j) x
```

### `PhyslibElectromagnetism.Curved.Charged.position`

The position derivative holds the coordinate velocity fixed.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.position
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {x : SpaceTime} (q : ℝ)
  (v : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx)
  (hg : ∀ (j k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z j k) x)
  (ha : ∀ (j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z j) x) :
  deriv
      (fun h =>
        PhyslibElectromagnetism.Curved.Charged.lagrangian q g A (x + h • Lorentz.Vector.basis i) v)
      0 =
    1 / 2 *
        PhyslibElectromagnetism.Curved.Charged.pair
          (PhyslibElectromagnetism.Curved.Charged.dg g x i) v v +
      q *
        PhyslibElectromagnetism.Curved.Charged.contract v
          (PhyslibElectromagnetism.Curved.Charged.dA A x i)
```

Hypotheses:

- `hg : ∀ (j k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z j k) x`
- `ha : ∀ (j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z j) x`

### `PhyslibElectromagnetism.Curved.Charged.EulerLagrange`

Euler–Lagrange equations as d(∂L/∂vⁱ)/dτ = ∂L/∂xⁱ.
Both partials are derivatives of the same minimally coupled Lagrangian.

```lean
def PhyslibElectromagnetism.Curved.Charged.EulerLagrange (q : ℝ)
  (g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (y : ℝ → SpaceTime)
  (u : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ) : Prop
```

Definition:

```lean
def EulerLagrange (q : ℝ) (g : SpaceTime 3 → Tensor) (A : SpaceTime 3 → Form)
    (y : ℝ → SpaceTime 3) (u : ℝ → Form) (t : ℝ) : Prop :=
  ∀ i : Idx, HasDerivAt (fun s =>
    deriv (fun h : ℝ => lagrangian q g A (y s) (u s + h • (Pi.single i 1 : Form))) 0)
    (deriv (fun h : ℝ => lagrangian q g A (y t + h • Lorentz.Vector.basis i) (u t)) 0) t
```

### `PhyslibElectromagnetism.Curved.Charged.mechanical`

Lorentz force in covector form. Subtracting the half-metric derivative
from the rate of mechanical momentum gives the covariant acceleration.
All along-curve derivatives follow from the chart chain rule.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.mechanical
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {q : ℝ} {y : ℝ → SpaceTime}
  {u : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i)
  (hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t))
  (ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t))
  (hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t)
  (he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Charged.lower (g (y s)) (u s) i)
    (1 / 2 *
        PhyslibElectromagnetism.Curved.Charged.pair
          (PhyslibElectromagnetism.Curved.Charged.dg g (y t) i) (u t) (u t) +
      q *
        PhyslibElectromagnetism.Curved.Charged.contract (u t)
          (PhyslibElectromagnetism.Curved.field A (y t) i))
    t
```

Hypotheses:

- `hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i`
- `hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t)`
- `ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t)`
- `hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t`
- `he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t`

### `PhyslibElectromagnetism.Curved.Charged.gamma`

Christoffel symbols of the first kind Γᵢⱼₖ, with the first index
lowered. They require only first partial derivatives of g.

```lean
def PhyslibElectromagnetism.Curved.Charged.gamma (g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (x : SpaceTime) (i j k : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gamma (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j k : Idx) :=
  (dg g x j i k + dg g x k i j - dg g x i j k) / 2
```

### `PhyslibElectromagnetism.Curved.Charged.lorentz`

The lower-index Lorentz equation gᵢⱼaʲ + Γᵢⱼₖuʲuᵏ = qFᵢⱼuʲ follows
from Euler–Lagrange and a differentiable chart velocity. The acceleration
a is the ordinary derivative of the velocity components.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.lorentz
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {q : ℝ} {y : ℝ → SpaceTime}
  {u : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ} {a : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i)
  (hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t))
  (ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t))
  (hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t)
  (hu : ∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => u s j) (a j) t)
  (he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Charged.lower (g (y t)) a i +
      PhyslibElectromagnetism.Curved.Charged.pair
        (PhyslibElectromagnetism.Curved.Charged.gamma g (y t) i) (u t) (u t) =
    q *
      PhyslibElectromagnetism.Curved.Charged.contract (u t)
        (PhyslibElectromagnetism.Curved.field A (y t) i)
```

Hypotheses:

- `hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i`
- `hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t)`
- `ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t)`
- `hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t`
- `hu : ∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => u s j) (a j) t`
- `he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t`

### `PhyslibElectromagnetism.Curved.Charged.orthogonal`

An electromagnetic field does no work along the four-velocity
itself. This is orthogonality in spacetime, not a claim about spatial work.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.orthogonal
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) :
  (PhyslibElectromagnetism.Curved.Charged.contract v fun i =>
      PhyslibElectromagnetism.Curved.Charged.contract v
        (PhyslibElectromagnetism.Curved.field A x i)) =
    0
```

### `PhyslibElectromagnetism.Curved.Charged.norm_deriv`

The derivative of g(u,u) vanishes. The metric and potential need
only be differentiable at the event, with a differentiable velocity there.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.norm_deriv
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {q : ℝ} {y : ℝ → SpaceTime}
  {u : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ} {a : PhyslibElectromagnetism.Curved.Form}
  (hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i)
  (hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t))
  (ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t))
  (hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t)
  (hu : ∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => u s j) (a j) t)
  (he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Charged.pair (g (y s)) (u s) (u s)) 0 t
```

Hypotheses:

- `hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i`
- `hg : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y t)`
- `ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y t)`
- `hy : HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u t)) t`
- `hu : ∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => u s j) (a j) t`
- `he : PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u t`

### `PhyslibElectromagnetism.Curved.Charged.norm_constant`

Timelike normalisation propagates along any classical solution on
an affine interval. The same argument preserves a null or spacelike value.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.norm_constant
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {q : ℝ} {y : ℝ → SpaceTime}
  {u : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  {a : ℝ → PhyslibElectromagnetism.Curved.Form} {T : ℝ} (hT : t ≤ T)
  (hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i)
  (h :
    ∀ s ∈ Set.Icc t T,
      (∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y s)) ∧
        (∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y s)) ∧
          HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u s)) s ∧
            (∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun l => u l j) (a s j) s) ∧
              PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u s) :
  PhyslibElectromagnetism.Curved.Charged.pair (g (y T)) (u T) (u T) =
    PhyslibElectromagnetism.Curved.Charged.pair (g (y t)) (u t) (u t)
```

Hypotheses:

- `hT : t ≤ T`
- `hs : ∀ (s : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx), g (y s) i j = g (y s) j i`
- `h : ∀ s ∈ Set.Icc t T, (∀ (i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z i j) (y s)) ∧ (∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z i) (y s)) ∧ HasDerivAt y (PhyslibElectromagnetism.Curved.Charged.tangent (u s)) s ∧ (∀ (j : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun l => u l j) (a s j) s) ∧ PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u s`

### `PhyslibElectromagnetism.Curved.Charged.canonical`

The canonical momentum covector includes the gauge potential.

```lean
def PhyslibElectromagnetism.Curved.Charged.canonical (q : ℝ) (g : PhyslibElectromagnetism.Curved.Tensor)
  (A v : PhyslibElectromagnetism.Curved.Form) : PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def canonical (q : ℝ) (g : Tensor) (A v : Form) : Form := lower g v + q • A
```

### `PhyslibElectromagnetism.Curved.Charged.hamiltonian`

Hamiltonian per unit mass in the inverse metric gi.

```lean
def PhyslibElectromagnetism.Curved.Charged.hamiltonian (q : ℝ)
  (gi : PhyslibElectromagnetism.Curved.Tensor) (A p : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def hamiltonian (q : ℝ) (gi : Tensor) (A p : Form) :=
  (1/2 : ℝ) * pair gi (p - q • A) (p - q • A)
```

### `PhyslibElectromagnetism.Curved.Charged.legendre`

Legendre transform. The inverse metric recovers the tangent from the
kinetic covector and the Hamiltonian equals both p·u−L and half g(u,u).
Hence proper-time normalisation gives the shell 2H = −1.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.legendre (q : ℝ)
  (g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (A : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime)
  (v : PhyslibElectromagnetism.Curved.Form) (gi : PhyslibElectromagnetism.Curved.Tensor)
  (hi :
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, gi i k * g x k j = if i = j then 1 else 0) :
  have p := PhyslibElectromagnetism.Curved.Charged.canonical q (g x) (A x) v;
  PhyslibElectromagnetism.Curved.Charged.lower gi (p - q • A x) = v ∧
    PhyslibElectromagnetism.Curved.Charged.hamiltonian q gi (A x) p =
        1 / 2 * PhyslibElectromagnetism.Curved.Charged.pair (g x) v v ∧
      PhyslibElectromagnetism.Curved.Charged.hamiltonian q gi (A x) p =
        PhyslibElectromagnetism.Curved.Charged.contract v p -
          PhyslibElectromagnetism.Curved.Charged.lagrangian q g A x v
```

Hypotheses:

- `hi : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, gi i k * g x k j = if i = j then 1 else 0`

### `PhyslibElectromagnetism.Curved.Charged.cyclic`

Cyclic coordinate theorem. A stationary or axisymmetric chart with
the same potential symmetry conserves the corresponding canonical momentum
(−E or L). No assumption about the mechanical momentum is required.

```lean
theorem PhyslibElectromagnetism.Curved.Charged.cyclic
  {g : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A : SpaceTime → PhyslibElectromagnetism.Curved.Form} {q : ℝ} {y : ℝ → SpaceTime}
  {u : ℝ → PhyslibElectromagnetism.Curved.Form} {t T : ℝ} (i : PhyslibElectromagnetism.Curved.Idx)
  (hT : t ≤ T)
  (hs : ∀ (s : ℝ) (j k : PhyslibElectromagnetism.Curved.Idx), g (y s) j k = g (y s) k j)
  (h :
    ∀ s ∈ Set.Icc t T,
      (∀ (j k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z j k) (y s)) ∧
        (∀ (j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z j) (y s)) ∧
          PhyslibElectromagnetism.Curved.Charged.dg g (y s) i = 0 ∧
            PhyslibElectromagnetism.Curved.Charged.dA A (y s) i = 0 ∧
              PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u s) :
  PhyslibElectromagnetism.Curved.Charged.canonical q (g (y T)) (A (y T)) (u T) i =
    PhyslibElectromagnetism.Curved.Charged.canonical q (g (y t)) (A (y t)) (u t) i
```

Hypotheses:

- `hT : t ≤ T`
- `hs : ∀ (s : ℝ) (j k : PhyslibElectromagnetism.Curved.Idx), g (y s) j k = g (y s) k j`
- `h : ∀ s ∈ Set.Icc t T, (∀ (j k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => g z j k) (y s)) ∧ (∀ (j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun z => A z j) (y s)) ∧ PhyslibElectromagnetism.Curved.Charged.dg g (y s) i = 0 ∧ PhyslibElectromagnetism.Curved.Charged.dA A (y s) i = 0 ∧ PhyslibElectromagnetism.Curved.Charged.EulerLagrange q g A y u s`
