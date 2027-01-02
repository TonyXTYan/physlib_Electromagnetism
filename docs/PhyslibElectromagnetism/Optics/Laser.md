# Class-B laser dynamics with spatial saturation

Module `PhyslibElectromagnetism.Optics.Laser`, source [`PhyslibElectromagnetism/Optics/Laser.lean`](../../../PhyslibElectromagnetism/Optics/Laser.lean).

Inversion x and photon intensity s are scaled to threshold and saturation
units. Pump r is relative to threshold. Atomic and photon lifetimes A and
P are positive seconds. Mode profiles are fixed nonnegative intensities
of mean one. The model neglects diffusion, spontaneous input (except in
the balance identity), noise and coherent intermode beats.

### `PhyslibElectromagnetism.Laser.equilibria`

Every steady state of the homogeneous unit-loss mode is dark or
gain-clamped. A positive photon population requires pump above one.

```lean
theorem PhyslibElectromagnetism.Laser.equilibria (r x s : ℝ) :
  r - x - x * s = 0 ∧ (x - 1) * s = 0 ↔ x = r ∧ s = 0 ∨ x = 1 ∧ s = r - 1
```

### `PhyslibElectromagnetism.Laser.relaxation`

Small perturbations u of inversion and v of light about (1,r−1)
obey a damped oscillator equation. The four derivative values are at
one time. The last hypothesis is the differentiated photon equation.

```lean
theorem PhyslibElectromagnetism.Laser.relaxation (r A P u v du dv ddv : ℝ) (hx : A * du = -r * u - v)
  (hs : P * dv = (r - 1) * u) (hs' : P * ddv = (r - 1) * du) :
  A * P * ddv + r * P * dv + (r - 1) * v = 0
```

Hypotheses:

- `hx : A * du = -r * u - v`
- `hs : P * dv = (r - 1) * u`
- `hs' : P * ddv = (r - 1) * du`

### `PhyslibElectromagnetism.Laser.saturation`

In one axial bin with local stimulated depletion d = Σ gain·weight·s,
inversion settles at r/(1+d). Increasing d at fixed positive pump burns
a deeper hole in the local inversion.

```lean
theorem PhyslibElectromagnetism.Laser.saturation (r d x : ℝ) (hd : 0 ≤ d) :
  r - x - d * x = 0 ↔ x = r / (1 + d)
```

Hypotheses:

- `hd : 0 ≤ d`

### `PhyslibElectromagnetism.Laser.coexistence`

For two identical gain profiles only equal losses permit positive
simultaneous stationary powers. For example g = a = b = 1 permits both.

```lean
theorem PhyslibElectromagnetism.Laser.coexistence (g a b s t : ℝ) (hs : 0 < s) (ht : 0 < t)
  (ha : (g - a) * s = 0) (hb : (g - b) * t = 0) : a = b
```

Hypotheses:

- `hs : 0 < s`
- `ht : 0 < t`
- `ha : (g - a) * s = 0`
- `hb : (g - b) * t = 0`

### `PhyslibElectromagnetism.Laser.competition`

The logarithmic power ratio drifts at the loss difference divided
by photon lifetime even during transients with time-dependent common gain.

```lean
theorem PhyslibElectromagnetism.Laser.competition (s t : ℝ → ℝ) (z g a b P : ℝ) (hp : 0 < P) (hs : 0 < s z)
  (ht : 0 < t z) (ds : HasDerivAt s ((g - a) * s z / P) z)
  (dt : HasDerivAt t ((g - b) * t z / P) z) :
  HasDerivAt (fun u => Real.log (s u) - Real.log (t u)) ((b - a) / P) z
```

Hypotheses:

- `hp : 0 < P`
- `hs : 0 < s z`
- `ht : 0 < t z`
- `ds : HasDerivAt s ((g - a) * s z / P) z`
- `dt : HasDerivAt t ((g - b) * t z / P) z`

### `PhyslibElectromagnetism.Laser.balance`

In a uniform two-mode cell, stimulated exchange cancels from
lifetime-weighted inversion plus light. The remaining terms are pump,
uncollected spontaneous decay and the two cavity losses.

```lean
theorem PhyslibElectromagnetism.Laser.balance (A P r x s t g h a b β γ dx ds dt : ℝ)
  (hx : A * dx = r - x - g * x * s - h * x * t) (hs : P * ds = (g * x - a) * s + β * x)
  (ht : P * dt = (h * x - b) * t + γ * x) :
  A * dx + P * (ds + dt) = r - (1 - β - γ) * x - a * s - b * t
```

Hypotheses:

- `hx : A * dx = r - x - g * x * s - h * x * t`
- `hs : P * ds = (g * x - a) * s + β * x`
- `ht : P * dt = (h * x - b) * t + γ * x`

### `PhyslibElectromagnetism.Laser.spatial`

Spatial hole burning in two equal bins. The two profiles are
(1+w,1−w) and (1−w,1+w), with 0 < w ≤ 1. For positive steady powers
s and t and unit gain coefficients, the loss difference must be
w times the inversion difference. Saturation fixes the sign of that
difference. Example: w = 1, r = 2, x = a = 1, y = b = 4/3,
s = 1/2, t = 1/4.

```lean
theorem PhyslibElectromagnetism.Laser.spatial (r w a b x y s t : ℝ) (hs : 0 < s) (ht : 0 < t)
  (hx : r = x * (1 + (1 + w) * s + (1 - w) * t)) (hy : r = y * (1 + (1 - w) * s + (1 + w) * t))
  (ha : (((1 + w) * x + (1 - w) * y) / 2 - a) * s = 0)
  (hb : (((1 - w) * x + (1 + w) * y) / 2 - b) * t = 0) :
  a - b = w * (x - y) ∧ (a - b) * (1 + s + t) = w ^ 2 * (x + y) * (t - s)
```

Hypotheses:

- `hs : 0 < s`
- `ht : 0 < t`
- `hx : r = x * (1 + (1 + w) * s + (1 - w) * t)`
- `hy : r = y * (1 + (1 - w) * s + (1 + w) * t)`
- `ha : (((1 + w) * x + (1 - w) * y) / 2 - a) * s = 0`
- `hb : (((1 - w) * x + (1 + w) * y) / 2 - b) * t = 0`
