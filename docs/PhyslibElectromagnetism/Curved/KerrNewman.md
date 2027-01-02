# Kerr–Newman solves Einstein–Maxwell

Module `PhyslibElectromagnetism.Curved.KerrNewman`, source [`PhyslibElectromagnetism/Curved/KerrNewman.lean`](../../../PhyslibElectromagnetism/Curved/KerrNewman.lean).

In Boyer–Lindquist coordinates with u = cos θ, the potential
A = −Qr/Σ (dt − a(1−u²)dφ) determines the field. Contract the curvature
of the metric independently and compare every component with 8π times
the stress tensor. Use G = c = 1 and Gaussian charge. The result holds
where Σ, Δ and 1−u² are nonzero. There is no assumption on the sign of
Δ or on the ordering of the mass, spin and charge parameters.

### `PhyslibElectromagnetism.Curved.Rotating.chart_regular`

Every regular point has a C² metric neighbourhood and negative inverse
determinant as required by the variational calculation.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.chart_regular {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.Gravity.Regular
    (PhyslibElectromagnetism.Curved.Rotating.chart M a Q) x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.chart_volume`

The invariant coordinate density equals Σ everywhere on the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.chart_volume {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.Gravity.weight
      (PhyslibElectromagnetism.Curved.Rotating.chart M a Q) x =
    PhyslibElectromagnetism.Curved.Rotating.weight a x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.smooth_flux`

First-order regularity of the electromagnetic density on the cosine chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.smooth_flux {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ContDiffAt ℝ 1
    (fun z =>
      PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
        (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
        z i j)
    x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.stationary_potential`

Stationarity for arbitrary compactly supported smooth component tests
inside the entire regular set.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.stationary_potential (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.stationary
    {z | PhyslibElectromagnetism.Curved.Rotating.regular M a Q z}
    (PhyslibElectromagnetism.Curved.Rotating.weight a)
    (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
    fun x x_1 => 0
```

### `PhyslibElectromagnetism.Curved.Rotating.einstein_maxwell`

Source-free Kerr–Newman on the regular chart. All variations of A
are supported in the chart and need not respect either Killing symmetry.
No continuation through Δ = 0 or source at Σ = 0 is assumed.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.einstein_maxwell (M a Q : ℝ) :
  (PhyslibElectromagnetism.Curved.stationary
      {z | PhyslibElectromagnetism.Curved.Rotating.regular M a Q z}
      (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      fun x x_1 => 0) ∧
    ∀ (x : SpaceTime),
      PhyslibElectromagnetism.Curved.Rotating.regular M a Q x →
        PhyslibElectromagnetism.Curved.closed
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
            x ∧
          (∀ (j : PhyslibElectromagnetism.Curved.Idx),
              PhyslibElectromagnetism.Curved.divergence
                  (PhyslibElectromagnetism.Curved.flux
                    (PhyslibElectromagnetism.Curved.Rotating.weight a)
                    (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
                    (PhyslibElectromagnetism.Curved.field
                      (PhyslibElectromagnetism.Curved.Rotating.potential a Q)))
                  x j =
                0) ∧
            ∀ (i j : Fin 1 ⊕ Fin 3),
              (PhyslibElectromagnetism.Curved.Rotating.chart M a Q).einsteinComp x i j =
                8 * Real.pi *
                  PhyslibElectromagnetism.Curved.stress
                    (PhyslibElectromagnetism.Curved.Rotating.metric M a Q x)
                    (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x)
                    (PhyslibElectromagnetism.Curved.field
                      (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
                    i j
```

### `PhyslibElectromagnetism.Curved.Rotating.patch`

The electromagnetic two-form is continuous on the full regular set,
including its disconnected components.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.patch (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Patch (PhyslibElectromagnetism.Curved.Rotating.chart M a Q)
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
    {z | PhyslibElectromagnetism.Curved.Rotating.regular M a Q z}
```

### `PhyslibElectromagnetism.Curved.Rotating.inhabited`

All real parameter triples have regular points. This witness is
equatorial and has Δ > 0.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.inhabited (M a Q : ℝ) :
  ∃ z, PhyslibElectromagnetism.Curved.Rotating.regular M a Q z
```

### `PhyslibElectromagnetism.Curved.Rotating.kerr_vacuum`

The Kerr vacuum for arbitrary spin is the uncharged case of the same
curvature computation. Every Ricci component vanishes on the chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.kerr_vacuum {M a : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a 0 x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Rotating.chart M a 0).ricciComp x i j = 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a 0 x`

### `PhyslibElectromagnetism.Curved.Rotating.rotating_example`

An explicit mixed component between the two horizons. At M = 2,
a = Q = 1, r = 2 and u = 0, both sides of Einstein's equation have a
nonzero tφ component.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.rotating_example {x : SpaceTime}
  (hx : x.val 3 (Sum.inr 0) = 2) (hu : x.val 3 (Sum.inr 1) = 0) :
  (PhyslibElectromagnetism.Curved.Rotating.chart 2 1 1).einsteinComp x (Sum.inl 0) (Sum.inr 2) =
      -3 / 64 ∧
    8 * Real.pi *
        PhyslibElectromagnetism.Curved.stress
          (PhyslibElectromagnetism.Curved.Rotating.metric 2 1 1 x)
          (PhyslibElectromagnetism.Curved.Rotating.inverse 2 1 1 x)
          (PhyslibElectromagnetism.Curved.field
            (PhyslibElectromagnetism.Curved.Rotating.potential 1 1) x)
          (Sum.inl 0) (Sum.inr 2) =
      -3 / 64
```

Hypotheses:

- `hx : x.val 3 (Sum.inr 0) = 2`
- `hu : x.val 3 (Sum.inr 1) = 0`

### `PhyslibElectromagnetism.Curved.Rotating.stationary_actions`

Both first variations vanish on the same chart. The first assertion
tests the coupled gravitational action in the metric and connection.
The second tests the Maxwell action in the potential.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.stationary_actions (M a Q : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.stationary
      (PhyslibElectromagnetism.Curved.Rotating.chart M a Q) 0
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      {z | PhyslibElectromagnetism.Curved.Rotating.regular M a Q z} ∧
    PhyslibElectromagnetism.Curved.stationary
      {z | PhyslibElectromagnetism.Curved.Rotating.regular M a Q z}
      (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      fun x x_1 => 0
```
