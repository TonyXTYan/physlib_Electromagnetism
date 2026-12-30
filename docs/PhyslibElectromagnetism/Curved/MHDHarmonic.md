# The gravitational principal block in harmonic gauge

Module `PhyslibElectromagnetism.Curved.MHDHarmonic`, source [`PhyslibElectromagnetism/Curved/MHDHarmonic.lean`](../../../PhyslibElectromagnetism/Curved/MHDHarmonic.lean).

At an event in an orthonormal frame take metric amplitude h and wave
covector ξ. The second-order part of the Einstein equations is obtained
from the Palatini variation by an affine connection increment vanishing
at the event. Its gradient is the principal Christoffel variation times
ξ. Algebraic stress terms have lower differential order.

### `PhyslibElectromagnetism.Curved.MHD.trace`

Lorentzian trace in the local orthonormal frame.

```lean
def PhyslibElectromagnetism.Curved.MHD.trace (H : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def trace (H : Tensor) := ∑ k, Fluid.eta k k * H k k
```

### `PhyslibElectromagnetism.Curved.MHD.normSq`

Squared Lorentz norm of a covector.

```lean
def PhyslibElectromagnetism.Curved.MHD.normSq (ξ : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def normSq (ξ : Form) := ∑ k, Fluid.eta k k * (ξ k)^2
```

### `PhyslibElectromagnetism.Curved.MHD.gauge`

Harmonic gauge contraction of the trace-reversed metric amplitude.

```lean
def PhyslibElectromagnetism.Curved.MHD.gauge (ξ : PhyslibElectromagnetism.Curved.Form)
  (H : PhyslibElectromagnetism.Curved.Tensor) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gauge (ξ : Form) (H : Tensor) (i : Idx) :=
  ∑ k, Fluid.eta k k * (ξ k * H k i - ξ i * H k k / 2)
```

### `PhyslibElectromagnetism.Curved.MHD.gamma`

Principal part of the Christoffel variation.

```lean
def PhyslibElectromagnetism.Curved.MHD.gamma (ξ : PhyslibElectromagnetism.Curved.Form)
  (H : PhyslibElectromagnetism.Curved.Tensor) (l i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gamma (ξ : Form) (H : Tensor) (l i j : Idx) :=
  Fluid.eta l l * (ξ i * H j l + ξ j * H i l - ξ l * H i j) / 2
```

### `PhyslibElectromagnetism.Curved.MHD.ricci`

Ricci principal symbol in Physlib's curvature convention.

```lean
def PhyslibElectromagnetism.Curved.MHD.ricci (ξ : PhyslibElectromagnetism.Curved.Form)
  (H : PhyslibElectromagnetism.Curved.Tensor) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def ricci (ξ : Form) (H : Tensor) (i j : Idx) :=
  ∑ k, (ξ k * gamma ξ H k j i - ξ j * gamma ξ H k k i)
```

### `PhyslibElectromagnetism.Curved.MHD.einstein`

Einstein principal symbol after trace reversal.

```lean
def PhyslibElectromagnetism.Curved.MHD.einstein (ξ : PhyslibElectromagnetism.Curved.Form)
  (H : PhyslibElectromagnetism.Curved.Tensor) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def einstein (ξ : Form) (H : Tensor) (i j : Idx) :=
  ricci ξ H i j - Fluid.eta i j * trace (ricci ξ H) / 2
```

### `PhyslibElectromagnetism.Curved.MHD.increment`

Affine connection perturbation realising the prescribed principal
derivatives at x.

```lean
def PhyslibElectromagnetism.Curved.MHD.increment (x : SpaceTime)
  (ξ : PhyslibElectromagnetism.Curved.Form) (H : PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Gravity.Connection
```

Definition:

```lean
def increment (x : SpaceTime 3) (ξ : Form) (H : Tensor) : Gravity.Connection :=
  fun y l i j => ∑ k, (y k - x k) * (ξ k * gamma ξ H l i j)
```

### `PhyslibElectromagnetism.Curved.MHD.palatini`

The principal Ricci symbol arises from the library's full Palatini
variation for every background connection.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.palatini (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (x : SpaceTime) (ξ : PhyslibElectromagnetism.Curved.Form)
  (H : PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Gravity.deltaRicci Γ
      (PhyslibElectromagnetism.Curved.MHD.increment x ξ H) x =
    PhyslibElectromagnetism.Curved.MHD.ricci ξ H
```

### `PhyslibElectromagnetism.Curved.MHD.reduced`

In harmonic gauge the Ricci symbol is a scalar wave operator
on each symmetric metric component.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.reduced {ξ : PhyslibElectromagnetism.Curved.Form}
  {H : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), H i j = H j i)
  (hg :
    ∀ (i : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.MHD.gauge ξ H i = 0)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.MHD.ricci ξ H i j =
    -(PhyslibElectromagnetism.Curved.MHD.normSq ξ * H i j) / 2
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), H i j = H j i`
- `hg : ∀ (i : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.MHD.gauge ξ H i = 0`

### `PhyslibElectromagnetism.Curved.MHD.null`

A nonzero symmetric metric mode satisfying the harmonic gauge and
Einstein principal equation has null wave covector.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.null {ξ : PhyslibElectromagnetism.Curved.Form}
  {H : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), H i j = H j i)
  (hg :
    ∀ (i : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.MHD.gauge ξ H i = 0)
  (he :
    ∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.MHD.einstein ξ H i j = 0)
  (hn : ∃ i j, H i j ≠ 0) : PhyslibElectromagnetism.Curved.MHD.normSq ξ = 0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), H i j = H j i`
- `hg : ∀ (i : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.MHD.gauge ξ H i = 0`
- `he : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.MHD.einstein ξ H i j = 0`
- `hn : ∃ i j, H i j ≠ 0`
