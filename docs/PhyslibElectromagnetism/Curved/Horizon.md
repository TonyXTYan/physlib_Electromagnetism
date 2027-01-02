# Kerr–Newman electrovacuum across the horizons

Module `PhyslibElectromagnetism.Curved.Horizon`, source [`PhyslibElectromagnetism/Curved/Horizon.lean`](../../../PhyslibElectromagnetism/Curved/Horizon.lean).

The metric and electromagnetic two-form solve the same variational
equations on an open chart containing every regular root of Δ. The
Christoffel calculation also determines the non-affinity of the null
generator at a root, without assuming subextremality or a sign of Δ.

### `PhyslibElectromagnetism.Curved.Ingoing.einstein`

Einstein's equation with the field from the regular gauge potential.
The proof covers all sixteen components even on a double root of Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.einstein {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).einsteinComp x i j =
    8 * Real.pi *
      PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x)
        (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
        i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.chart_regular`

Every regular point has a C² metric neighbourhood and negative inverse
determinant as required by the variational calculation.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.chart_regular {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Gravity.Regular
    (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.chart_volume`

The invariant coordinate density equals Σ everywhere on the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.chart_volume {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.Gravity.weight (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q)
      x =
    PhyslibElectromagnetism.Curved.Rotating.weight a x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.patch`

The regular metric and two-form define a patch for the coupled
action. The field is the same component function on the reference chart.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.patch (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Patch (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q)
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
    {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}
```

### `PhyslibElectromagnetism.Curved.Ingoing.stationary_potential`

Stationarity for arbitrary compactly supported smooth component tests
inside the entire regular set.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.stationary_potential (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.stationary {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}
    (PhyslibElectromagnetism.Curved.Rotating.weight a)
    (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q)
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
    fun x x_1 => 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.einstein_maxwell`

Both Maxwell equations and all Einstein equations at every regular
advanced point, with no assumption on Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.einstein_maxwell {a : ℝ} {x : SpaceTime} (M Q : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x ∧
    (∀ (j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.divergence
            (PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
              (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q)
              (PhyslibElectromagnetism.Curved.field
                (PhyslibElectromagnetism.Curved.Rotating.potential a Q)))
            x j =
          0) ∧
      ∀ (i j : Fin 1 ⊕ Fin 3),
        (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).einsteinComp x i j =
          8 * Real.pi *
            PhyslibElectromagnetism.Curved.stress
              (PhyslibElectromagnetism.Curved.Ingoing.metric M a Q x)
              (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q x)
              (PhyslibElectromagnetism.Curved.field
                (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
              i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`

### `PhyslibElectromagnetism.Curved.Ingoing.stationary_actions`

Both first variations vanish on the same chart. The first assertion
tests the coupled gravitational action in the metric and connection.
The second tests the Maxwell action in the potential.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.stationary_actions (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.stationary
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) 0
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z} ∧
    PhyslibElectromagnetism.Curved.stationary
      {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}
      (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Ingoing.inverse M a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      fun x x_1 => 0
```

### `PhyslibElectromagnetism.Curved.Ingoing.stationary_connections`

On the advanced patch all C¹ stationary connections are exactly
the projective shifts of the calculated Kerr–Newman connection.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.stationary_connections {a : ℝ} (M Q : ℝ)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (hΓ :
    PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ
      {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}) :
  (PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) 0
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      Γ {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z} fun x => True) ↔
    ∀ (y : SpaceTime),
      PhyslibElectromagnetism.Curved.Ingoing.regular a y →
        Γ y =
          PhyslibElectromagnetism.Curved.Gravity.Palatini.project
            (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel
            (PhyslibElectromagnetism.Curved.Gravity.Palatini.freedom
              (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) Γ)
            y
```

Hypotheses:

- `hΓ : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}`

### `PhyslibElectromagnetism.Curved.Ingoing.stationary_symmetric`

With torsion-free connections and tests, stationarity characterises
the Levi-Civita connection on the entire advanced patch.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.stationary_symmetric {a : ℝ} (M Q : ℝ)
  (Γ : PhyslibElectromagnetism.Curved.Gravity.Connection)
  (hΓ :
    PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ
      {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z})
  (hs :
    ∀ (y : SpaceTime),
      PhyslibElectromagnetism.Curved.Ingoing.regular a y →
        PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)) :
  PhyslibElectromagnetism.Curved.Gravity.Palatini.Joint
      (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q) 0
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      Γ {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}
      PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree ↔
    ∀ (y : SpaceTime),
      PhyslibElectromagnetism.Curved.Ingoing.regular a y →
        Γ y = (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel y
```

Hypotheses:

- `hΓ : PhyslibElectromagnetism.Curved.Gravity.Palatini.Smooth Γ {z | PhyslibElectromagnetism.Curved.Ingoing.regular a z}`
- `hs : ∀ (y : SpaceTime), PhyslibElectromagnetism.Curved.Ingoing.regular a y → PhyslibElectromagnetism.Curved.Gravity.Palatini.TorsionFree (Γ y)`

### `PhyslibElectromagnetism.Curved.Ingoing.horizon_example`

At the outer horizon r = 4 of M = 3, a = Q = 2 there is a
nonzero mixed rψ component of the coupled equations.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.horizon_example {x : SpaceTime}
  (hr : x.val 3 (Sum.inr 0) = 4) (hu : x.val 3 (Sum.inr 1) = 0) :
  PhyslibElectromagnetism.Curved.Rotating.delta 3 2 2 (x.val 3 (Sum.inr 0)) = 0 ∧
    PhyslibElectromagnetism.Curved.Ingoing.regular 2 x ∧
      (PhyslibElectromagnetism.Curved.Ingoing.chart 3 2 2).einsteinComp x (Sum.inr 0) (Sum.inr 2) =
          1 / 32 ∧
        8 * Real.pi *
            PhyslibElectromagnetism.Curved.stress
              (PhyslibElectromagnetism.Curved.Ingoing.metric 3 2 2 x)
              (PhyslibElectromagnetism.Curved.Ingoing.inverse 3 2 2 x)
              (PhyslibElectromagnetism.Curved.field
                (PhyslibElectromagnetism.Curved.Rotating.potential 2 2) x)
              (Sum.inr 0) (Sum.inr 2) =
          1 / 32
```

Hypotheses:

- `hr : x.val 3 (Sum.inr 0) = 4`
- `hu : x.val 3 (Sum.inr 1) = 0`
