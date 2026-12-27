# Quasistatic relay energetics

Module `PhyslibElectromagnetism.Nonlinear.Hysteresis`, source [`PhyslibElectromagnetism/Nonlinear/Hysteresis.lean`](../../../PhyslibElectromagnetism/Nonlinear/Hysteresis.lean).

Use a single material axis. Each independent Preisach relay contributes
±w in A/m. Its upper and lower switching fields are u and l in A/m,
with l < u. Write k = μ₀ w > 0 in tesla. Each switch occurs at the
first threshold crossing as the internal field varies continuously.
Work is the magnetic contribution ∫ μ₀ H dM per unit volume in J/m³.
Only the irreversible branch enters the relay results. An optional
smooth reversible term is treated separately.

A path here records signs after successive monotone field intervals.
Intervals without a switch may be included. The work uses the threshold
field at each transition and is independent of the rate of traversal.

### `PhyslibElectromagnetism.Hysteresis.relay`

A false state is a negative domain. At either threshold use the
state just after switching. Choose l < u for ordered thresholds.

```lean
def PhyslibElectromagnetism.Hysteresis.relay (l u H : ℝ) (old : Bool) : Bool
```

Definition:

```lean
def relay (l u H : ℝ) (old : Bool) : Bool :=
  if u ≤ H then true else if H ≤ l then false else old
```

### `PhyslibElectromagnetism.Hysteresis.return_max`

Return point memory. Starting below the inner reversal, returning
to a previous maximum restores the sign reached on the first visit.
This applies to each relay independently, including threshold equality.

```lean
theorem PhyslibElectromagnetism.Hysteresis.return_max (l u start low high : ℝ) (old : Bool)
  (hs : start ≤ low) (hl : low ≤ high) :
  have peak :=
    PhyslibElectromagnetism.Hysteresis.relay l u high
      (PhyslibElectromagnetism.Hysteresis.relay l u start old);
  PhyslibElectromagnetism.Hysteresis.relay l u high
      (PhyslibElectromagnetism.Hysteresis.relay l u low peak) =
    peak
```

Hypotheses:

- `hs : start ≤ low`
- `hl : low ≤ high`

### `PhyslibElectromagnetism.Hysteresis.return_min`

The dual return point statement for a previous minimum.

```lean
theorem PhyslibElectromagnetism.Hysteresis.return_min (l u start low high : ℝ) (old : Bool)
  (hs : high ≤ start) (hl : low ≤ high) :
  have valley :=
    PhyslibElectromagnetism.Hysteresis.relay l u low
      (PhyslibElectromagnetism.Hysteresis.relay l u start old);
  PhyslibElectromagnetism.Hysteresis.relay l u low
      (PhyslibElectromagnetism.Hysteresis.relay l u high valley) =
    valley
```

Hypotheses:

- `hs : high ≤ start`
- `hl : low ≤ high`

### `PhyslibElectromagnetism.Hysteresis.stored`

Magnetic bias energy with a constant chosen to make the two
possible storage values nonnegative when k ≥ 0.

```lean
def PhyslibElectromagnetism.Hysteresis.stored (l u k : ℝ) (s : Bool) : ℝ
```

Definition:

```lean
def stored (l u k : ℝ) (s : Bool) : ℝ :=
  k * (|(l+u)/2| + if s then (l+u)/2 else -(l+u)/2)
```

### `PhyslibElectromagnetism.Hysteresis.work`

Work of the field at a switch between two signs.

```lean
def PhyslibElectromagnetism.Hysteresis.work (l u k : ℝ) (before after : Bool) : ℝ
```

Definition:

```lean
def work (l u k : ℝ) (before after : Bool) : ℝ :=
  if before = after then 0 else if after then 2*k*u else -2*k*l
```

### `PhyslibElectromagnetism.Hysteresis.work_split`

The exact work split gives heat k(u−l) per switch.

```lean
theorem PhyslibElectromagnetism.Hysteresis.work_split (l u k : ℝ) (before after : Bool) :
  PhyslibElectromagnetism.Hysteresis.work l u k before after =
    PhyslibElectromagnetism.Hysteresis.stored l u k after -
        PhyslibElectromagnetism.Hysteresis.stored l u k before +
      if before = after then 0 else k * (u - l)
```

### `PhyslibElectromagnetism.Hysteresis.cycle_work`

Work on a full switching cycle equals four times coercivity times
the induction weight k. Bias cancels.

```lean
theorem PhyslibElectromagnetism.Hysteresis.cycle_work (l u k : ℝ) :
  PhyslibElectromagnetism.Hysteresis.work l u k false true +
      PhyslibElectromagnetism.Hysteresis.work l u k true false =
    4 * k * ((u - l) / 2)
```

### `PhyslibElectromagnetism.Hysteresis.lastSign`

Final sign after traversing the supplied sequence of signs.

```lean
def PhyslibElectromagnetism.Hysteresis.lastSign (s : Bool) : List Bool → Bool
```

Definition:

```lean
def lastSign (s : Bool) : List Bool → Bool
  | [] => s
  | t :: rest => lastSign t rest
```

### `PhyslibElectromagnetism.Hysteresis.pathWork`

Work accumulated by one relay over a finite sequence of signs.

```lean
def PhyslibElectromagnetism.Hysteresis.pathWork (l u k : ℝ) (s : Bool) : List Bool → ℝ
```

Definition:

```lean
def pathWork (l u k : ℝ) (s : Bool) : List Bool → ℝ
  | [] => 0
  | t :: rest => work l u k s t + pathWork l u k t rest
```

### `PhyslibElectromagnetism.Hysteresis.passive`

With positive induction weight and ordered thresholds the work
dominates the storage change, even on an open path.

```lean
theorem PhyslibElectromagnetism.Hysteresis.passive (l u k : ℝ) (hlu : l < u) (hk : 0 < k) (s : Bool)
  (path : List Bool) :
  PhyslibElectromagnetism.Hysteresis.stored l u k
        (PhyslibElectromagnetism.Hysteresis.lastSign s path) -
      PhyslibElectromagnetism.Hysteresis.stored l u k s ≤
    PhyslibElectromagnetism.Hysteresis.pathWork l u k s path
```

Hypotheses:

- `hlu : l < u`
- `hk : 0 < k`

### `PhyslibElectromagnetism.Hysteresis.closed_path`

A closed path of the relay cannot deliver net work to the source.

```lean
theorem PhyslibElectromagnetism.Hysteresis.closed_path (l u k : ℝ) (hlu : l < u) (hk : 0 < k) (s : Bool)
  (path : List Bool) (closed : PhyslibElectromagnetism.Hysteresis.lastSign s path = s) :
  0 ≤ PhyslibElectromagnetism.Hysteresis.pathWork l u k s path
```

Hypotheses:

- `hlu : l < u`
- `hk : 0 < k`
- `closed : PhyslibElectromagnetism.Hysteresis.lastSign s path = s`

### `PhyslibElectromagnetism.Hysteresis.reversible`

With x = H/Hs, the reversible magnetisation Ms tanh x has storage
μ₀ Ms Hs times this dimensionless function.

```lean
def PhyslibElectromagnetism.Hysteresis.reversible (x : ℝ) : ℝ
```

Definition:

```lean
def reversible (x : ℝ) := x * Real.tanh x - Real.log (Real.cosh x)
```

### `PhyslibElectromagnetism.Hysteresis.reversible_rate`

The reversible branch satisfies dU = μ₀ H dM. In scaled variables
the storage derivative is x times the slope of tanh.

```lean
theorem PhyslibElectromagnetism.Hysteresis.reversible_rate (x : ℝ) :
  HasDerivAt PhyslibElectromagnetism.Hysteresis.reversible (x / Real.cosh x ^ 2) x
```
