# Extremal Kerr–Newman horizon shifts

Module `PhyslibElectromagnetism.Curved.ExtremeShift`, source [`PhyslibElectromagnetism/Curved/ExtremeShift.lean`](../../../PhyslibElectromagnetism/Curved/ExtremeShift.lean).

For M² = a² + Q² the stationary time has a first-order pole as well
as a logarithm. Use alternating advanced and time-reversed advanced
charts with signs of the potential reversed. The shift between them
is an involution on each of the two open radial components. A rescaled
time separates the future and past copies of the degenerate horizon.

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.square`

The horizon polynomial has a double zero at M.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.square {M a Q : ℝ} (he : M ^ 2 = a ^ 2 + Q ^ 2)
  (r : ℝ) : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = (r - M) ^ 2
```

Hypotheses:

- `he : M ^ 2 = a ^ 2 + Q ^ 2`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.starTime`

Extremal tortoise coordinate with a fixed integration constant.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.starTime (M a r : ℝ) : ℝ
```

Definition:

```lean
def starTime (M a r : ℝ) := r + 2*M*log (r-M) - (M^2+a^2)/(r-M)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.starAngle`

Extremal azimuth primitive.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.starAngle (M a r : ℝ) : ℝ
```

Definition:

```lean
def starAngle (M a r : ℝ) := -a/(r-M)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.starGauge`

Gauge transformation when the regular time chart is reversed.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.starGauge (M Q r : ℝ) : ℝ
```

Definition:

```lean
def starGauge (M Q r : ℝ) := 2*Q*(log (r-M) - M/(r-M))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.slopes`

All three shifts have their required derivatives on either side
of the degenerate horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.slopes {M a Q r : ℝ} (he : M ^ 2 = a ^ 2 + Q ^ 2)
  (hn : r ≠ M) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Kruskal.Extremal.starTime M a)
      ((r ^ 2 + a ^ 2) / PhyslibElectromagnetism.Curved.Rotating.delta M a Q r) r ∧
    HasDerivAt (PhyslibElectromagnetism.Curved.Kruskal.Extremal.starAngle M a)
        (a / PhyslibElectromagnetism.Curved.Rotating.delta M a Q r) r ∧
      HasDerivAt (PhyslibElectromagnetism.Curved.Kruskal.Extremal.starGauge M Q)
        (2 * Q * r / PhyslibElectromagnetism.Curved.Rotating.delta M a Q r) r
```

Hypotheses:

- `he : M ^ 2 = a ^ 2 + Q ^ 2`
- `hn : r ≠ M`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect`

Reverse both cyclic coordinates about the two radial primitives.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect (M a : ℝ) (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def reflect (M a : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  principal (2*starTime M a (x U₁)-x V₀) (x Z₂)
    (2*starAngle M a (x U₁)-x P₃) (x U₁)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac`

Jacobian of the transition between the two regular time charts.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.jac (M a Q r : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def jac (M a Q r : ℝ) (i j : Idx) :=
  if i = V₀ then if j = V₀ then (-1 : ℝ) else if j = U₁ then 2*(r^2+a^2)/delta M a Q r else 0
  else if i = P₃ then if j = P₃ then -1 else if j = U₁ then 2*a/delta M a Q r else 0
  else if i = j then 1 else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect_analytic`

The change is analytic on the two components.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect_analytic {M : ℝ} {x : SpaceTime} (a : ℝ)
  (hn : x.val 3 (Sum.inr 0) ≠ M) (i : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun y => (PhyslibElectromagnetism.Curved.Kruskal.Extremal.reflect M a y).val 3 i) x
```

Hypotheses:

- `hn : x.val 3 (Sum.inr 0) ≠ M`

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator`

Continuous expression for (r−M)(v−r*) including r = M.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator (M a v r : ℝ) : ℝ
```

Definition:

```lean
def separator (M a v r : ℝ) :=
  (r-M)*(v-r) - 2*M*((r-M)*log (r-M)) + (M^2+a^2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator_cont`

Unlike the unscaled tortoise coordinate the separator has a
finite continuous extension to all radii.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator_cont (M a : ℝ) :
  Continuous fun z => PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator M a z.1 z.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator_flip`

Opposite signs of the separator agree under the transition.
The two limiting values at r = M are distinct for M > 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator_flip {M r : ℝ} (a v : ℝ) (hn : r ≠ M) :
  -PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator M a
        (2 * PhyslibElectromagnetism.Curved.Kruskal.Extremal.starTime M a r - v) r =
    PhyslibElectromagnetism.Curved.Kruskal.Extremal.separator M a v r
```

Hypotheses:

- `hn : r ≠ M`
