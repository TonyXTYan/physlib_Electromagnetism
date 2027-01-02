# Retarded point-charge field from the Liénard–Wiechert potential

Module `PhyslibElectromagnetism.Curved.Retarded`, source [`PhyslibElectromagnetism/Curved/Retarded.lean`](../../../PhyslibElectromagnetism/Curved/Retarded.lean).

Choose a fixed inertial Cartesian basis at the observation event, with the
emission event instantaneously at rest and the first spatial axis pointing
from the charge to the observer. The acceleration has components
α(z,−√(1−z²),0) in these axes. The axes remain fixed during differentiation.
Use signature (−,+,+,+), c = 1 and Gaussian charge.

The point-charge potential is an input. The implicit function theorem gives
a differentiable local retarded-time branch from a C¹ source curve and
positive null radius. Its gradient follows from the cone constraint. For
example a static charge at the origin has retarded time t−r for r > 0.

### `PhyslibElectromagnetism.Curved.RadiationReaction.separation`

Separation of observation x from the source worldline Y at the
proper time τ(x) of emission.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.separation
  (Y : ℝ → PhyslibElectromagnetism.Curved.Form) (τ : SpaceTime → ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def separation (Y : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3) (i : Idx) :=
  x i - Y (τ x) i
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.distance`

Retarded distance −u·(x−Y).

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.distance
  (Y u : ℝ → PhyslibElectromagnetism.Curved.Form) (τ : SpaceTime → ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def distance (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3) :=
  -mink (u (τ x)) (separation Y τ x)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert`

The Liénard–Wiechert covector potential q uᵢ / R.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert (q : ℝ)
  (Y u : ℝ → PhyslibElectromagnetism.Curved.Form) (τ : SpaceTime → ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def lienardWiechert (q : ℝ) (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (i : Idx) :=
  (if i = time then -q else q) * u (τ x) i / distance Y u τ x
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.acceleration`

Acceleration in the fixed radiation basis.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.acceleration (α z : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def acceleration (α z : ℝ) (i : Idx) :=
  if i = R₁ then α*z else if i = Θ₂ then -α * Real.sqrt (1-z^2) else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Emission`

Local data on a differentiable branch of the future null cone.
Here R > 0 is the rest-frame radius and z the polar direction cosine.

```lean
structure PhyslibElectromagnetism.Curved.RadiationReaction.Emission
  (Y u : ℝ → PhyslibElectromagnetism.Curved.Form) (τ : SpaceTime → ℝ) (x : SpaceTime) (R α z : ℝ) :
  Prop
```

Definition:

```lean
structure Emission (Y u : ℝ → Form) (τ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (R α z : ℝ) : Prop where
  positive : 0 < R
  polar : z ∈ Set.Icc (-1) 1
  smooth : DifferentiableAt ℝ τ x
  cone : ∀ᶠ y in 𝓝 x, mink (separation Y τ y) (separation Y τ y) = 0
  ray : ∀ j, separation Y τ x j = if j = time ∨ j = R₁ then R else 0
  comoving : u (τ x) = rest
  velocity : ∀ j, HasDerivAt (fun s => Y s j) (u (τ x) j) (τ x)
  accel : ∀ j, HasDerivAt (fun s => u s j) (acceleration α z j) (τ x)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.retarded_gradient`

The gradient of the retarded proper time is dt−dr in the instantaneous
rest frame. It follows by differentiating the local null-cone constraint.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.retarded_gradient
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv i τ x =
    (if i = PhyslibElectromagnetism.Curved.Slice.time then 1 else 0) -
      if i = PhyslibElectromagnetism.Curved.Slice.space 0 then 1 else 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.distance_eq`

The invariant retarded distance at rest equals the positive ray radius.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.distance_eq
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z) :
  PhyslibElectromagnetism.Curved.RadiationReaction.distance Y u τ x = R
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.distance_partial`

The derivative of the retarded distance retains the source acceleration.
This term cancels the longitudinal radiation field.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.distance_partial
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv i (PhyslibElectromagnetism.Curved.RadiationReaction.distance Y u τ) x =
    (if i = PhyslibElectromagnetism.Curved.Slice.space 0 then 1 else 0) -
      R * α * z * SpaceTime.deriv i τ x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.field_eq`

The Liénard–Wiechert potential differentiates to the full retarded
field, including the Coulomb term, with no radiation-zone limit.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.field_eq
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z) (q : ℝ) :
  PhyslibElectromagnetism.Curved.field
      (PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert q Y u τ) x =
    PhyslibElectromagnetism.Curved.RadiationReaction.retarded q α R z
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.emission_exists`

Existence and local uniqueness of the retarded-time branch. A C¹
worldline suffices, since the derivative of the cone constraint with respect
to emission time is 2R at rest. The velocity must also have the specified
acceleration at the emission event. No global uniqueness is asserted.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.emission_exists
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {x : SpaceTime} {R α z s : ℝ} (hR : 0 < R)
  (hz : z ∈ Set.Icc (-1) 1)
  (hY : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun l => Y l i) s)
  (hr :
    ∀ (i : Fin 1 ⊕ Fin 3),
      x.val 3 i - Y s i =
        if
            i = PhyslibElectromagnetism.Curved.Slice.time ∨
              i = PhyslibElectromagnetism.Curved.Slice.space 0 then
          R
        else 0)
  (hu : u s = PhyslibElectromagnetism.Curved.Fluid.rest)
  (hv : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun l => Y l i) (u s i) s)
  (ha :
    ∀ (i : PhyslibElectromagnetism.Curved.Idx),
      HasDerivAt (fun l => u l i)
        (PhyslibElectromagnetism.Curved.RadiationReaction.acceleration α z i) s) :
  ∃ τ,
    PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z ∧
      τ x = s ∧
        ∀ᶠ (p : SpaceTime × ℝ) in nhds (x, s),
          (PhyslibElectromagnetism.Curved.RadiationReaction.mink (fun i => p.1.val 3 i - Y p.2 i)
                fun i => p.1.val 3 i - Y p.2 i) =
              0 ↔
            τ p.1 = p.2
```

Hypotheses:

- `hR : 0 < R`
- `hz : z ∈ Set.Icc (-1) 1`
- `hY : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 1 (fun l => Y l i) s`
- `hr : ∀ (i : Fin 1 ⊕ Fin 3), x.val 3 i - Y s i = if i = PhyslibElectromagnetism.Curved.Slice.time ∨ i = PhyslibElectromagnetism.Curved.Slice.space 0 then R else 0`
- `hu : u s = PhyslibElectromagnetism.Curved.Fluid.rest`
- `hv : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun l => Y l i) (u s i) s`
- `ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun l => u l i) (PhyslibElectromagnetism.Curved.RadiationReaction.acceleration α z i) s`

### `PhyslibElectromagnetism.Curved.RadiationReaction.potential_flux`

Direct angular power law for the differentiated potential at the
observation event.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.potential_flux
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z) (q : ℝ) :
  2 * Real.pi * R ^ 2 *
      -PhyslibElectromagnetism.Curved.stress PhyslibElectromagnetism.Curved.Fluid.eta
          PhyslibElectromagnetism.Curved.Fluid.eta
          (PhyslibElectromagnetism.Curved.field
            (PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert q Y u τ) x)
          PhyslibElectromagnetism.Curved.Slice.time (PhyslibElectromagnetism.Curved.Slice.space 0) =
    q ^ 2 * α ^ 2 / 2 * (1 - z ^ 2)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.potential_larmor`

Integrating the stress of the Liénard–Wiechert potentials gives the
Larmor law. Each z uses inertial axes aligned with its own ray and the same
proper acceleration magnitude α. Values outside the polar interval do
not enter the integral.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.potential_larmor {R α : ℝ} (q : ℝ)
  {Y u : ℝ → ℝ → PhyslibElectromagnetism.Curved.Form} {τ : ℝ → SpaceTime → ℝ} {x : ℝ → SpaceTime}
  (h :
    ∀ z ∈ Set.Icc (-1) 1,
      PhyslibElectromagnetism.Curved.RadiationReaction.Emission (Y z) (u z) (τ z) (x z) R α z) :
  ∫ (z : ℝ) in -1..1,
      2 * Real.pi * R ^ 2 *
        -PhyslibElectromagnetism.Curved.stress PhyslibElectromagnetism.Curved.Fluid.eta
            PhyslibElectromagnetism.Curved.Fluid.eta
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert q (Y z) (u z) (τ z))
              (x z))
            PhyslibElectromagnetism.Curved.Slice.time
            (PhyslibElectromagnetism.Curved.Slice.space 0) =
    PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q * α ^ 2
```

Hypotheses:

- `h : ∀ z ∈ Set.Icc (-1) 1, PhyslibElectromagnetism.Curved.RadiationReaction.Emission (Y z) (u z) (τ z) (x z) R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.lienard_power`

Liénard power in an arbitrary inertial frame. Here v is the lab
three-velocity sampled along proper time and w = dv/dt is the coordinate
acceleration at the event. The factor γ = dt/dτ enters both the velocity
and its derivative. The formula includes longitudinal and transverse
acceleration, and needs no division by the speed.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.lienard_power (q : ℝ) {v : ℝ → Fin 3 → ℝ}
  {w : Fin 3 → ℝ} {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hv :
    ∀ᶠ (s : ℝ) in nhds t,
      ∀ (i : Fin 3),
        u s (PhyslibElectromagnetism.Curved.Slice.space i) =
          u s PhyslibElectromagnetism.Curved.Slice.time * v s i)
  (hw :
    ∀ (i : Fin 3),
      HasDerivAt (fun s => v s i) (u t PhyslibElectromagnetism.Curved.Slice.time * w i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.power q (a t) =
    PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q *
      (u t PhyslibElectromagnetism.Curved.Slice.time ^ 4 * ∑ i, w i ^ 2 +
        u t PhyslibElectromagnetism.Curved.Slice.time ^ 6 * (∑ i, v t i * w i) ^ 2)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hv : ∀ᶠ (s : ℝ) in nhds t, ∀ (i : Fin 3), u s (PhyslibElectromagnetism.Curved.Slice.space i) = u s PhyslibElectromagnetism.Curved.Slice.time * v s i`
- `hw : ∀ (i : Fin 3), HasDerivAt (fun s => v s i) (u t PhyslibElectromagnetism.Curved.Slice.time * w i) t`
