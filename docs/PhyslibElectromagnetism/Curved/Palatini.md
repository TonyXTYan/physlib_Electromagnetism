# Ricci variation at the Levi-Civita connection

Module `PhyslibElectromagnetism.Curved.Palatini`, source [`PhyslibElectromagnetism/Curved/Palatini.lean`](../../../PhyslibElectromagnetism/Curved/Palatini.lean).

Physlib's Riemann convention is Rᵏᵢₖⱼ = ∂ₖΓᵏⱼᵢ − ∂ⱼΓᵏₖᵢ + ΓΓ − ΓΓ.
We vary the affine connection as an independent field, as in the first-order
Palatini action. The background is the Levi-Civita connection of the
metric. Even a variation with torsion gives a pure divergence after
contraction with the metric density. No curvature equation is used.

### `PhyslibElectromagnetism.Curved.Gravity.Connection`

A connection or connection perturbation in this chart, with the
upper index first.

```lean
abbrev PhyslibElectromagnetism.Curved.Gravity.Connection : Type
```

Definition:

```lean
abbrev Connection := SpaceTime 3 → Idx → Idx → Idx → ℝ
```

### `PhyslibElectromagnetism.Curved.Gravity.ricci`

Ricci tensor of an arbitrary connection, traced from Physlib's
Riemann tensor with exactly the same index order as CoordinateMetric.

```lean
def PhyslibElectromagnetism.Curved.Gravity.ricci (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def ricci (Γ : Connection) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  ∑ k, riemannOfConnectionComp (Γ x) (fun a b c d => ∂_ a (fun y => Γ y b c d) x) k i k j
```

### `PhyslibElectromagnetism.Curved.Gravity.ricci_christoffel`

With the Levi-Civita connection, the connection trace agrees with Physlib’s Ricci tensor.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.ricci_christoffel (C : GeneralRelativity.CoordinateMetric) :
  PhyslibElectromagnetism.Curved.Gravity.ricci C.christoffel = C.ricciComp
```

### `PhyslibElectromagnetism.Curved.Gravity.deltaRicci`

Linearised Ricci tensor. The two quadratic terms in curvature
give four terms in its derivative.

```lean
def PhyslibElectromagnetism.Curved.Gravity.deltaRicci
  (Γ L : PhyslibElectromagnetism.Curved.Gravity.Connection) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def deltaRicci (Γ L : Connection) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  ∑ k, (∂_ k (fun y => L y k j i) x - ∂_ j (fun y => L y k k i) x +
    ∑ a, (L x k k a * Γ x a j i + Γ x k k a * L x a j i -
      (L x k j a * Γ x a k i + Γ x k j a * L x a k i)))
```

### `PhyslibElectromagnetism.Curved.Gravity.ricci_derivative`

The connection path is differentiated before contracting the
Ricci tensor. The last hypothesis expresses commuting the parameter
derivative with spatial and temporal derivatives in the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.ricci_derivative
  {Γ : ℝ → PhyslibElectromagnetism.Curved.Gravity.Connection}
  {L : PhyslibElectromagnetism.Curved.Gravity.Connection} {x : SpaceTime}
  (hc :
    ∀ (i j k : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => Γ s x i j k) (L x i j k) 0)
  (hd :
    ∀ (a : Fin 1 ⊕ Fin 3) (i j k : PhyslibElectromagnetism.Curved.Idx),
      HasDerivAt (fun s => SpaceTime.deriv a (fun y => Γ s y i j k) x)
        (SpaceTime.deriv a (fun y => L y i j k) x) 0)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Gravity.ricci (Γ s) x i j)
    (PhyslibElectromagnetism.Curved.Gravity.deltaRicci (Γ 0) L x i j) 0
```

Hypotheses:

- `hc : ∀ (i j k : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => Γ s x i j k) (L x i j k) 0`
- `hd : ∀ (a : Fin 1 ⊕ Fin 3) (i j k : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => SpaceTime.deriv a (fun y => Γ s y i j k) x) (SpaceTime.deriv a (fun y => L y i j k) x) 0`

### `PhyslibElectromagnetism.Curved.Gravity.ricci_linear`

For a linear perturbation the mixed derivative hypothesis follows
from the chart product and sum rules.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.ricci_linear {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Gravity.ricci (C.christoffel + s • L) x i j)
    (PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j) 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x`

### `PhyslibElectromagnetism.Curved.Gravity.boundary`

The standard Einstein-Hilbert boundary vector density
w(gⁱʲ δΓᵏⱼᵢ − gⁱᵏ δΓʲⱼᵢ).

```lean
def PhyslibElectromagnetism.Curved.Gravity.boundary (C : GeneralRelativity.CoordinateMetric)
  (L : PhyslibElectromagnetism.Curved.Gravity.Connection) (k : PhyslibElectromagnetism.Curved.Idx)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def boundary (C : CoordinateMetric 3) (L : Connection) (k : Idx) (x : SpaceTime 3) : ℝ :=
  ∑ i, ∑ j, (weighted C x i j * L x k j i - weighted C x i k * L x j j i)
```

### `PhyslibElectromagnetism.Curved.Gravity.palatini`

Palatini's identity in divergence form. The terms quadratic in
connection and perturbation cancel the differentiated metric density.
This holds for every differentiable connection perturbation L.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.palatini {C : GeneralRelativity.CoordinateMetric}
  {L : PhyslibElectromagnetism.Curved.Gravity.Connection} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x) :
  ∑ i,
      ∑ j,
        PhyslibElectromagnetism.Curved.Gravity.weighted C x i j *
          PhyslibElectromagnetism.Curved.Gravity.deltaRicci C.christoffel L x i j =
    ∑ k, SpaceTime.deriv k (PhyslibElectromagnetism.Curved.Gravity.boundary C L k) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hl : ∀ (a i j : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => L y a i j) x`
