# Rectilinear motion under the finite retarded recoil

Module `PhyslibElectromagnetism.Curved.Runaway`, source [`PhyslibElectromagnetism/Curved/Runaway.lean`](../../../PhyslibElectromagnetism/Curved/Runaway.lean).

Use Gaussian charge units, c = 1 and signature (−,+,+,+). A signed
rapidity ρ along the x axis determines the unit four-velocity, with
signed proper acceleration α = dρ/dτ. The longitudinal electric field
Fₓ₀ = E along the particle is prescribed as a function of proper time.
The external sources producing E are outside the model. As in
`FinitePart`, both cuts of the retarded tube precede the evaluation
event. The equation for the finite recoil reduces exactly to a scalar
equation for α. We study its free and terminal-value solutions.

The time direction of a boundary condition matters. A finite recoil
computed entirely from the past can still admit exponential growth.
Selecting a solution by future quiescence can give acceleration before
an applied pulse.

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.velocity`

Future unit four-velocity of rectilinear motion at rapidity r.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.velocity (r : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def velocity (r : ℝ) (i : Idx) : ℝ :=
  if i = time then Real.cosh r else if i = X then Real.sinh r else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.direction`

The positive unit spatial axis of the instantaneous rest frame.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.direction (r : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def direction (r : ℝ) (i : Idx) : ℝ :=
  if i = time then Real.sinh r else if i = X then Real.cosh r else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.acceleration`

Four-acceleration along the moving spatial axis.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.acceleration (ρ α : ℝ → ℝ) (t : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def acceleration (ρ α : ℝ → ℝ) (t : ℝ) (i : Idx) :=
  α t * direction (ρ t) i
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.electric`

The external field has only a longitudinal electric component.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.electric (E : ℝ)
  (i k : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def electric (E : ℝ) (i k : Idx) : ℝ :=
  if i = X ∧ k = time then E else if i = time ∧ k = X then -E else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion`

The equation of motion for differentiable signed acceleration and
dρ/dτ = α. The recoil is the limit of the retarded stress flux between
emission times τ−2R and τ−2R/3 after the Coulomb mass subtraction.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion (m q : ℝ) (E ρ α : ℝ → ℝ) : Prop
```

Definition:

```lean
def Motion (m q : ℝ) (E ρ α : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt ρ (α t) t) ∧ Differentiable ℝ α ∧
    ∀ t, Tendsto (fun R i => external q (electric (E t)) (velocity (ρ t)) i +
      subtracted q (-2) (-(2/3)) (velocity ∘ ρ) (acceleration ρ α) t R i)
        (𝓝[>] 0) (𝓝 (fun i => m * acceleration ρ α t i))
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.proper`

The rapidity parametrisation realises the proper-time hypothesis.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.proper {ρ α : ℝ → ℝ}
  (hρ : ∀ (s : ℝ), HasDerivAt ρ (α s) s) (t : ℝ) :
  PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt
    (PhyslibElectromagnetism.Curved.RadiationReaction.Line.velocity ∘ ρ)
    (PhyslibElectromagnetism.Curved.RadiationReaction.Line.acceleration ρ α) t
```

Hypotheses:

- `hρ : ∀ (s : ℝ), HasDerivAt ρ (α s) s`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.norm`

The invariant acceleration is the square of the signed scalar α.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.norm (ρ α : ℝ → ℝ) (t : ℝ) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.acceleration ρ α t)
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.acceleration ρ α t) =
    α t ^ 2
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.motion_iff`

Exact scalar equation for rectilinear motion with nonzero charge.
The independent variable is proper time. No bound on speed or acceleration
beyond the rapidity parametrisation is required.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.motion_iff {m q : ℝ} {E ρ α : ℝ → ℝ}
  (hq : q ≠ 0) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α ↔
    (∀ (t : ℝ), HasDerivAt ρ (α t) t) ∧
      ∀ (t : ℝ),
        HasDerivAt α
          ((m * α t - q * E t) / PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q) t
```

Hypotheses:

- `hq : q ≠ 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.rapidity`

Rapidity obtained by accumulating signed proper acceleration, with
initial rapidity zero.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.rapidity (α : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
def rapidity (α : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, α s
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.free`

A growing proper acceleration in the absence of any applied field.
Its initial signed magnitude is one.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.free (m q t : ℝ) : ℝ
```

Definition:

```lean
def free (m q : ℝ) (t : ℝ) := Real.exp (m / coefficient q * t)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.runaway`

Exact relativistic runaway for positive mass and nonzero charge. The
solution exists for every finite proper time and the proper acceleration
tends to infinity.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.runaway {m q : ℝ} (hm : 0 < m) (hq : q ≠ 0) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q (fun x => 0)
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.rapidity
        (PhyslibElectromagnetism.Curved.RadiationReaction.Line.free m q))
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.free m q) ∧
    PhyslibElectromagnetism.Curved.RadiationReaction.Line.free m q 0 = 1 ∧
      Filter.Tendsto (PhyslibElectromagnetism.Curved.RadiationReaction.Line.free m q) Filter.atTop
        Filter.atTop
```

Hypotheses:

- `hm : 0 < m`
- `hq : q ≠ 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.weighted`

Integrating-factor weight applied to the electric driving term.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.weighted (m q : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
def weighted (m q : ℝ) (E : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(m / coefficient q * t)) * (q * E t / coefficient q)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal`

The final-value solution with zero acceleration at T.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal (m q : ℝ) (E : ℝ → ℝ) (T t : ℝ) : ℝ
```

Definition:

```lean
def terminal (m q : ℝ) (E : ℝ → ℝ) (T t : ℝ) :=
  Real.exp (m / coefficient q * t) * ∫ s in t..T, weighted m q E s
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_motion`

For any continuous prescribed electric field, imposing zero
acceleration at T yields a solution of the full four-component recoil
equation at every proper time.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_motion {q : ℝ} {E : ℝ → ℝ} (m T : ℝ)
  (hq : q ≠ 0) (hE : Continuous E) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E
    (PhyslibElectromagnetism.Curved.RadiationReaction.Line.rapidity
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q E T))
    (PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q E T)
```

Hypotheses:

- `hq : q ≠ 0`
- `hE : Continuous E`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.transfer`

An exact transfer identity between any two events on a solution.
The external field is evaluated along the trajectory.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.transfer {m q : ℝ} {E ρ α : ℝ → ℝ}
  (hq : q ≠ 0) (hE : Continuous E)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α) (t T : ℝ) :
  Real.exp (-(m / PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q * t)) * α t =
    Real.exp (-(m / PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q * T)) * α T +
      ∫ (s : ℝ) in t..T, PhyslibElectromagnetism.Curved.RadiationReaction.Line.weighted m q E s
```

Hypotheses:

- `hq : q ≠ 0`
- `hE : Continuous E`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_unique`

Uniqueness of signed acceleration given a terminal condition.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_unique {m q : ℝ} {E ρ α : ℝ → ℝ}
  {T : ℝ} (hq : q ≠ 0) (hE : Continuous E)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α) (hT : α T = 0) :
  α = PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q E T
```

Hypotheses:

- `hq : q ≠ 0`
- `hE : Continuous E`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α`
- `hT : α T = 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_after`

A field switched off after T gives identically zero acceleration
there for the final-value solution.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal_after {t : ℝ} {E : ℝ → ℝ} {T : ℝ}
  (m q : ℝ) (h0 : ∀ s ≥ T, E s = 0) (ht : T ≤ t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q E T t = 0
```

Hypotheses:

- `h0 : ∀ s ≥ T, E s = 0`
- `ht : T ≤ t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.bounded_unique`

For positive mass, future boundedness alone forces the final-value
solution if the applied field is eventually zero.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.bounded_unique {m q : ℝ} {E ρ α : ℝ → ℝ}
  {T : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hE : Continuous E) (h0 : ∀ s ≥ T, E s = 0)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α)
  (hb : ∃ K, ∀ᶠ (s : ℝ) in Filter.atTop, |α s| ≤ K) :
  α = PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q E T
```

Hypotheses:

- `hm : 0 < m`
- `hq : q ≠ 0`
- `hE : Continuous E`
- `h0 : ∀ s ≥ T, E s = 0`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q E ρ α`
- `hb : ∃ K, ∀ᶠ (s : ℝ) in Filter.atTop, |α s| ≤ K`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse`

A continuous, nonnegative, compactly supported electric pulse of
duration T > 0, in proper time.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse (T s : ℝ) : ℝ
```

Definition:

```lean
def pulse (T s : ℝ) := max 0 (s * (T-s))
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse_solution`

A concrete solution for positive charge and a compact electric pulse
of positive duration T. The acceleration vanishes after the pulse and is
already positive at every event preceding the pulse.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse_solution {q T : ℝ} (m : ℝ) (hT : 0 < T)
  (hq : 0 < q) :
  have a :=
    PhyslibElectromagnetism.Curved.RadiationReaction.Line.terminal m q
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T) T;
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T)
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.rapidity a) a ∧
    (∀ s ≤ 0, PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T s = 0 ∧ 0 < a s) ∧
      ∀ s ≥ T, PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T s = 0 ∧ a s = 0
```

Hypotheses:

- `hT : 0 < T`
- `hq : 0 < q`

### `PhyslibElectromagnetism.Curved.RadiationReaction.Line.preacceleration`

Preacceleration is unavoidable for this pulse if the charge and
mass are positive and the proper acceleration remains bounded into the
future. No final value is prescribed.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.Line.preacceleration {m q t : ℝ} {ρ α : ℝ → ℝ}
  {T : ℝ} (hm : 0 < m) (hq : 0 < q) (hT : 0 < T)
  (h :
    PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q
      (PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T) ρ α)
  (hb : ∃ K, ∀ᶠ (s : ℝ) in Filter.atTop, |α s| ≤ K) (ht : t ≤ 0) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T t = 0 ∧ 0 < α t
```

Hypotheses:

- `hm : 0 < m`
- `hq : 0 < q`
- `hT : 0 < T`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Line.Motion m q (PhyslibElectromagnetism.Curved.RadiationReaction.Line.pulse T) ρ α`
- `hb : ∃ K, ∀ᶠ (s : ℝ) in Filter.atTop, |α s| ≤ K`
- `ht : t ≤ 0`
