# Stationarity of the covariant Maxwell action

Module `PhyslibElectromagnetism.Curved.Action`, source [`PhyslibElectromagnetism/Curved/Action.lean`](../../../PhyslibElectromagnetism/Curved/Action.lean).

In an open chart we integrate the **change** in the Lagrangian. This works
even when the background has infinite action. Smooth tests are compactly
supported inside the chart. Integration by parts uses the coordinate Haar
measure with the metric density already in the integrand. The fundamental
lemma of the calculus of variations then gives a pointwise equation.

### `PhyslibElectromagnetism.Curved.actionChange`

Change in the action for A ↦ A + s u dxʲ. The background source term
cancels. F is the unperturbed two-form, w = √(−det g), gi the inverse
metric and J the contravariant four-current.

```lean
def PhyslibElectromagnetism.Curved.actionChange (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (J : SpaceTime → PhyslibElectromagnetism.Curved.Form) (j : PhyslibElectromagnetism.Curved.Idx)
  (u : SpaceTime → ℝ) (s : ℝ) : ℝ
```

Definition:

```lean
def actionChange (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (J : SpaceTime 3 → Form) (j : Idx) (u : SpaceTime 3 → ℝ) (s : ℝ) : ℝ :=
  ∫ x, lagrangian (w x) (gi x) (fun a b =>
    F x a b + s * wedge j (fun i => ∂_ i u x) a b) (0 + s * J x j * u x) -
    lagrangian (w x) (gi x) (F x) 0
```

### `PhyslibElectromagnetism.Curved.stationary`

Stationarity under every compactly supported smooth component test.

```lean
def PhyslibElectromagnetism.Curved.stationary (U : Set SpaceTime) (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (J : SpaceTime → PhyslibElectromagnetism.Curved.Form) : Prop
```

Definition:

```lean
def stationary (U : Set (SpaceTime 3)) (w : SpaceTime 3 → ℝ)
    (gi F : SpaceTime 3 → Tensor) (J : SpaceTime 3 → Form) : Prop :=
  ∀ (j : Idx) (u : SpaceTime 3 → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
    tsupport u ⊆ U → HasDerivAt (actionChange w gi F J j u) 0 0
```

### `PhyslibElectromagnetism.Curved.RegularAction`

Smoothness required on the open set U only. F need not have a global
potential. The symmetry assumptions are algebraic on the whole chart.

```lean
structure PhyslibElectromagnetism.Curved.RegularAction (U : Set SpaceTime) (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (J : SpaceTime → PhyslibElectromagnetism.Curved.Form) : Prop
```

Definition:

```lean
structure RegularAction (U : Set (SpaceTime 3)) (w : SpaceTime 3 → ℝ)
    (gi F : SpaceTime 3 → Tensor) (J : SpaceTime 3 → Form) : Prop where
  isOpen : IsOpen U
  symm : ∀ x i j, gi x i j = gi x j i
  skew : ∀ x i j, F x i j = -F x j i
  volume : ContinuousOn w U
  inverse : ∀ i j, ContinuousOn (fun x => gi x i j) U
  source : ∀ j, ContinuousOn (fun x => w x * J x j) U
  density : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ 1 (fun y => flux w gi F y i j) x
```

### `PhyslibElectromagnetism.Curved.variation`

First variation after integration by parts, with the full metric
density differentiated. No field equation or boundary term is assumed.

```lean
theorem PhyslibElectromagnetism.Curved.variation {U : Set SpaceTime} {w : SpaceTime → ℝ}
  {gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {J : SpaceTime → PhyslibElectromagnetism.Curved.Form} {u : SpaceTime → ℝ}
  (h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J)
  (j : PhyslibElectromagnetism.Curved.Idx) (hu : ContDiff ℝ (↑⊤) u) (hc : HasCompactSupport u)
  (hs : tsupport u ⊆ U) :
  HasDerivAt (PhyslibElectromagnetism.Curved.actionChange w gi F J j u)
    (∫ (x : SpaceTime),
      u x *
        (w x * J x j +
          PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux w gi F) x
              j /
            (4 * Real.pi)))
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J`
- `hu : ContDiff ℝ (↑⊤) u`
- `hc : HasCompactSupport u`
- `hs : tsupport u ⊆ U`

### `PhyslibElectromagnetism.Curved.stationary_iff`

The inhomogeneous Maxwell equations are equivalent to stationarity
of the covariant action on the open chart. With Fᵢ₀ = Eᵢ the sign on
the first-index divergence is negative.

```lean
theorem PhyslibElectromagnetism.Curved.stationary_iff {U : Set SpaceTime} {w : SpaceTime → ℝ}
  {gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {J : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J) :
  PhyslibElectromagnetism.Curved.stationary U w gi F J ↔
    ∀ x ∈ U,
      ∀ (j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux w gi F) x j =
          -(4 * Real.pi) * w x * J x j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RegularAction U w gi F J`
