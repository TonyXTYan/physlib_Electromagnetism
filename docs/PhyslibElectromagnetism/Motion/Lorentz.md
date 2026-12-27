# Lorentz motion in uniform crossed fields

Module `PhyslibElectromagnetism.Motion.Lorentz`, source [`PhyslibElectromagnetism/Motion/Lorentz.lean`](../../../PhyslibElectromagnetism/Motion/Lorentz.lean).

In right-handed Cartesian axes take prescribed fields **E** = (0,E,0) V/m
and **B** = (0,0,B) T. A nonrelativistic test particle has charge q in C
and positive mass m in kg. The drift u = E/B in m/s is independent of q.
Write ω = q B/m in rad/s, retaining its sign. For ω > 0 the relative
velocity turns from +x towards −y. Time t is in seconds. The constants
a,b are the initial velocity components relative to the drift, in m/s.

The explicit functions are smooth. There are no self-fields, collisions
or radiation reaction. Setting E = 0 recovers pure magnetic gyration.

### `PhyslibElectromagnetism.Lorentz.vx`

Laboratory x velocity for drift u and signed angular frequency ω.

```lean
def PhyslibElectromagnetism.Lorentz.vx (u a b ω t : ℝ) : ℝ
```

Definition:

```lean
def vx (u a b ω t : ℝ) : ℝ := u + a * cos (ω*t) + b * sin (ω*t)
```

### `PhyslibElectromagnetism.Lorentz.vy`

Laboratory y velocity for signed angular frequency ω.

```lean
def PhyslibElectromagnetism.Lorentz.vy (a b ω t : ℝ) : ℝ
```

Definition:

```lean
def vy (a b ω t : ℝ) : ℝ := b * cos (ω*t) - a * sin (ω*t)
```

### `PhyslibElectromagnetism.Lorentz.initial`

The relative velocity starts at (a,b).

```lean
theorem PhyslibElectromagnetism.Lorentz.initial (u a b ω : ℝ) :
  PhyslibElectromagnetism.Lorentz.vx u a b ω 0 = u + a ∧
    PhyslibElectromagnetism.Lorentz.vy a b ω 0 = b
```

### `PhyslibElectromagnetism.Lorentz.speed_sq`

The speed in the drifting frame is constant for every time and either
sign of the angular frequency.

```lean
theorem PhyslibElectromagnetism.Lorentz.speed_sq (u a b ω t : ℝ) :
  (PhyslibElectromagnetism.Lorentz.vx u a b ω t - u) ^ 2 +
      PhyslibElectromagnetism.Lorentz.vy a b ω t ^ 2 =
    a ^ 2 + b ^ 2
```

### `PhyslibElectromagnetism.Lorentz.acceleration`

The planar acceleration is the signed quarter-turn of the relative
velocity, scaled by ω.

```lean
theorem PhyslibElectromagnetism.Lorentz.acceleration (u a b ω t : ℝ) :
  HasDerivAt (PhyslibElectromagnetism.Lorentz.vx u a b ω)
      (ω * PhyslibElectromagnetism.Lorentz.vy a b ω t) t ∧
    HasDerivAt (PhyslibElectromagnetism.Lorentz.vy a b ω)
      (-ω * (PhyslibElectromagnetism.Lorentz.vx u a b ω t - u)) t
```

### `PhyslibElectromagnetism.Lorentz.lorentz_equation`

For m > 0 and B ≠ 0 the explicit velocities solve m v' = q(E + v × B).
The axial velocity w is constant. No restriction on the sign of q or E.

```lean
theorem PhyslibElectromagnetism.Lorentz.lorentz_equation (m q E B a b w t : ℝ) (hm : 0 < m) (hB : B ≠ 0) :
  have u := E / B;
  have ω := q * B / m;
  HasDerivAt (PhyslibElectromagnetism.Lorentz.vx u a b ω)
      (q * (PhyslibElectromagnetism.Lorentz.vy a b ω t * B) / m) t ∧
    HasDerivAt (PhyslibElectromagnetism.Lorentz.vy a b ω)
        (q * (E - PhyslibElectromagnetism.Lorentz.vx u a b ω t * B) / m) t ∧
      HasDerivAt (fun x => w) 0 t
```

Hypotheses:

- `hm : 0 < m`
- `hB : B ≠ 0`

### `PhyslibElectromagnetism.Lorentz.orbit`

For nonzero ω these displacements from the initial point have the
prescribed velocity. The guiding centre advances at speed u along x.

```lean
theorem PhyslibElectromagnetism.Lorentz.orbit (u a b w ω t : ℝ) (hω : ω ≠ 0) :
  HasDerivAt (fun s => u * s + (b - PhyslibElectromagnetism.Lorentz.vy a b ω s) / ω)
      (PhyslibElectromagnetism.Lorentz.vx u a b ω t) t ∧
    HasDerivAt (fun s => (PhyslibElectromagnetism.Lorentz.vx u a b ω s - (u + a)) / ω)
        (PhyslibElectromagnetism.Lorentz.vy a b ω t) t ∧
      HasDerivAt (fun s => w * s) w t
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibElectromagnetism.Lorentz.radius_sq`

For ω ≠ 0 the transverse displacement lies on a circle about the moving
centre (u t + b/ω, −a/ω), with squared radius (a²+b²)/ω² in m².

```lean
theorem PhyslibElectromagnetism.Lorentz.radius_sq (u a b ω t : ℝ) (hω : ω ≠ 0) :
  have x := u * t + (b - PhyslibElectromagnetism.Lorentz.vy a b ω t) / ω;
  have y := (PhyslibElectromagnetism.Lorentz.vx u a b ω t - (u + a)) / ω;
  (x - (u * t + b / ω)) ^ 2 + (y - -a / ω) ^ 2 = (a ^ 2 + b ^ 2) / ω ^ 2
```

Hypotheses:

- `hω : ω ≠ 0`
