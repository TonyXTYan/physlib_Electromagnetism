# Radiation and the local Lorentz–Abraham–Dirac balance

Module `PhyslibElectromagnetism.Curved.RadiationReaction`, source [`PhyslibElectromagnetism/Curved/RadiationReaction.lean`](../../../PhyslibElectromagnetism/Curved/RadiationReaction.lean).

Flat spacetime with orthonormal axes, signature (−,+,+,+), Gaussian charge,
c = 1. The independent variable τ is proper time. Start with the retarded
point-charge field in the instantaneous rest frame and evaluate the Maxwell
stress on a sphere. The polar axis is the acceleration, and the angular
variable is its direction cosine z. Energy flux is integrated in z after
the azimuthal integral. R is the positive light-cone radius.

For the local balance assume outgoing four-momentum parallel to the
four-velocity, with the radiated rest-frame power just obtained, and a bound
momentum proportional to acceleration with a constant coefficient. The
calculation does not regularise the singular field of a point source. It
does not include curved-spacetime tail or Ricci terms. Units of acceleration
are inverse length, and q² has units of mass times length.

### `PhyslibElectromagnetism.Curved.RadiationReaction.retarded`

Liénard–Wiechert field at retarded rest, in the orthonormal
(t,r,θ,φ) frame. The radial term decays as R⁻² and the transverse
electric and azimuthal magnetic components as R⁻¹.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.retarded (q α R z : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def retarded (q α R z : ℝ) (i j : Idx) : ℝ :=
  let e := q / R^2
  let b := q * α * Real.sqrt (1-z^2) / R
  if i = time then if j = R₁ then -e else if j = Θ₂ then -b else 0
  else if i = R₁ then if j = time then e else if j = Θ₂ then b else 0
  else if i = Θ₂ then if j = time then b else if j = R₁ then -b else 0 else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.angularPower`

Outgoing power per unit direction cosine computed from −T₀ᵣ.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.angularPower (q α R z : ℝ) : ℝ
```

Definition:

```lean
def angularPower (q α R z : ℝ) :=
  2 * Real.pi * R^2 * (-stress eta eta (retarded q α R z) time R₁)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.angular_flux`

The Coulomb component contributes no radial energy flux. Valid on any
positive light-cone radius, including both limiting polar directions.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.angular_flux (q α : ℝ) {R z : ℝ} (hr : 0 < R)
  (hz : z ∈ Set.Icc (-1) 1) :
  PhyslibElectromagnetism.Curved.RadiationReaction.angularPower q α R z =
    q ^ 2 * α ^ 2 / 2 * (1 - z ^ 2)
```

Hypotheses:

- `hr : 0 < R`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.RadiationReaction.coefficient`

Larmor coefficient for a charge q.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.coefficient (q : ℝ) : ℝ
```

Definition:

```lean
def coefficient (q : ℝ) := 2 * q^2 / 3
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.larmor`

The rest-frame radiation power follows by integration of the
stress. At zero acceleration the integral vanishes for every R > 0.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.larmor (q α : ℝ) {R : ℝ} (hr : 0 < R) :
  ∫ (z : ℝ) in -1..1, PhyslibElectromagnetism.Curved.RadiationReaction.angularPower q α R z =
    PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q * α ^ 2
```

Hypotheses:

- `hr : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.axial_moment`

The axial first moment of the outgoing energy flux vanishes by the
same integration. The transverse first moments cancel by axial symmetry.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.axial_moment (q α : ℝ) {R : ℝ} (hr : 0 < R) :
  ∫ (z : ℝ) in -1..1, z * PhyslibElectromagnetism.Curved.RadiationReaction.angularPower q α R z = 0
```

Hypotheses:

- `hr : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.mink`

Minkowski pairing with the metric of `Fluid` and the convention
of `Charged.lorentz`.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.mink (u v : PhyslibElectromagnetism.Curved.Form) :
  ℝ
```

Definition:

```lean
def mink (u v : Form) := Charged.pair eta u v
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt`

Future-directed unit four-velocity and its proper-time derivative,
in a neighbourhood of the event. Inertial motion with u = rest and a = 0
is an example.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt
  (u a : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ) : Prop
```

Definition:

```lean
def ProperAt (u a : ℝ → Form) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, 0 < u s time ∧ mink (u s) (u s) = -1 ∧
    ∀ i, HasDerivAt (fun l => u l i) (a s i) s
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_orthogonal`

Differentiating the proper-time constraint yields u·a = 0.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_orthogonal
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink (u t) (a t) = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.jerk_projection`

A second differentiation fixes the timelike projection of the
proper-time derivative j of the acceleration.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.jerk_projection
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink (u t) j =
    -PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_nonneg`

The four-acceleration is spacelike or zero, even when its temporal
component is nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_nonneg
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) :
  0 ≤ PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_pos`

Strict positivity of the proper acceleration squared away from
inertial events.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.acceleration_pos
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) (ha : a t ≠ 0) :
  0 < PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `ha : a t ≠ 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.power`

Radiated energy per unit coordinate time equals the scalar rest
power, since the time component of κ(a·a)u is κ(a·a)dt/dτ.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.power (q : ℝ)
  (a : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def power (q : ℝ) (a : Form) := coefficient q * mink a a
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.power_eq_integral`

Covariant power agrees with the angular integral for the magnitude
of proper acceleration, and is independent of the radius.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.power_eq_integral
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ} (q : ℝ)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) {R : ℝ} (hr : 0 < R) :
  PhyslibElectromagnetism.Curved.RadiationReaction.power q (a t) =
    ∫ (z : ℝ) in -1..1,
      PhyslibElectromagnetism.Curved.RadiationReaction.angularPower q
        (√(PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t))) R z
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hr : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.power_positive`

A nonzero charge radiates positive energy precisely when it has
nonzero four-acceleration.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.power_positive
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {t q : ℝ} (hq : q ≠ 0)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) :
  0 < PhyslibElectromagnetism.Curved.RadiationReaction.power q (a t) ↔ a t ≠ 0
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.external`

Four-force from a prescribed electromagnetic field F. Raising the
first index of qFᵢⱼuʲ changes the sign of its temporal component.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.external (q : ℝ)
  (F : PhyslibElectromagnetism.Curved.Tensor) (u : PhyslibElectromagnetism.Curved.Form)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def external (q : ℝ) (F : Tensor) (u : Form) (i : Idx) :=
  q * (if i = time then -force F u i else force F u i)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.external_orthogonal`

Antisymmetry makes the external four-force orthogonal to u.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.external_orthogonal
  {F : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i) (q : ℝ)
  (v : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink v
      (PhyslibElectromagnetism.Curved.RadiationReaction.external q F v) =
    0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`

### `PhyslibElectromagnetism.Curved.RadiationReaction.dressed`

Mechanical plus bound four-momentum. χ is left free until the
proper-time and balance constraints determine it.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.dressed (m χ : ℝ)
  (v b : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def dressed (m χ : ℝ) (v b : Form) (i : Idx) := m * v i - χ * b i
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.Balance`

Local four-momentum balance. Assume outgoing rate κ(a·a)u, with
zero net spatial momentum in the instantaneous rest frame and energy
given by the angular integral. The bound momentum is linear in acceleration.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.Balance (m q χ : ℝ)
  (F : PhyslibElectromagnetism.Curved.Tensor) (u a : ℝ → PhyslibElectromagnetism.Curved.Form)
  (t : ℝ) : Prop
```

Definition:

```lean
def Balance (m q χ : ℝ) (F : Tensor) (u a : ℝ → Form) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => dressed m χ (u s) (a s) i)
    (external q F (u t) i - power q (a t) * u t i) t
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.reaction`

Local Lorentz–Abraham–Dirac reaction four-force.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.reaction (q : ℝ)
  (v b j : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def reaction (q : ℝ) (v b j : Form) (i : Idx) :=
  coefficient q * (j i - mink b b * v i)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.reaction_orthogonal`

The reaction preserves the mass shell, including at inertial events.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.reaction_orthogonal
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form} {t : ℝ}
  (q : ℝ) (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink (u t)
      (PhyslibElectromagnetism.Curved.RadiationReaction.reaction q (u t) (a t) j) =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.lad_iff`

For κ = 2q²/3 the local balance law is equivalent to the full
third-order Lorentz–Abraham–Dirac equation, with no division by acceleration.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.lad_iff
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form}
  {t m q : ℝ} {F : PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q
      (PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q) F u a t ↔
    ∀ (i : PhyslibElectromagnetism.Curved.Idx),
      m * a t i =
        PhyslibElectromagnetism.Curved.RadiationReaction.external q F (u t) i +
          PhyslibElectromagnetism.Curved.RadiationReaction.reaction q (u t) (a t) j i
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.coefficient_unique`

The coefficient of the bound term is fixed by four-momentum balance
and orthogonality at any event with nonzero acceleration. In particular,
there is no freedom to change this constant while retaining the same
radiation and the assumed linear bound momentum.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.coefficient_unique
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form}
  {t m q χ : ℝ} {F : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) (ha : a t ≠ 0)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t)
  (hb : PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q χ F u a t) :
  χ = PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `ha : a t ≠ 0`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`
- `hb : PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q χ F u a t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.work`

Work of the electric field per unit proper time. Here uⁱ = γvⁱ.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.work (q : ℝ)
  (F : PhyslibElectromagnetism.Curved.Tensor) (u : PhyslibElectromagnetism.Curved.Form) : ℝ
```

Definition:

```lean
def work (q : ℝ) (F : Tensor) (u : Form) := q * (e F ⬝ᵥ spatial u)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.energy_balance`

Energy accounting for a varying external field. Work equals mechanical
energy gained, minus the change κΔa⁰, plus the outgoing radiation. If the
endpoints have equal temporal acceleration the bound contribution cancels.
Assume the local balance and integrability of the two power terms.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.energy_balance
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {m q : ℝ}
  {F : ℝ → PhyslibElectromagnetism.Curved.Tensor} {s t : ℝ}
  (h :
    ∀ l ∈ Set.uIcc s t,
      (∀ (i j : PhyslibElectromagnetism.Curved.Idx), F l i j = -F l j i) ∧
        PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q
          (PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q) (F l) u a l)
  (hw :
    IntervalIntegrable
      (fun l => PhyslibElectromagnetism.Curved.RadiationReaction.work q (F l) (u l))
      MeasureTheory.volume s t)
  (hp :
    IntervalIntegrable
      (fun l =>
        PhyslibElectromagnetism.Curved.RadiationReaction.power q (a l) *
          u l PhyslibElectromagnetism.Curved.Slice.time)
      MeasureTheory.volume s t) :
  ∫ (l : ℝ) in s..t, PhyslibElectromagnetism.Curved.RadiationReaction.work q (F l) (u l) =
    m *
          (u t PhyslibElectromagnetism.Curved.Slice.time -
            u s PhyslibElectromagnetism.Curved.Slice.time) -
        PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q *
          (a t PhyslibElectromagnetism.Curved.Slice.time -
            a s PhyslibElectromagnetism.Curved.Slice.time) +
      ∫ (l : ℝ) in s..t,
        PhyslibElectromagnetism.Curved.RadiationReaction.power q (a l) *
          u l PhyslibElectromagnetism.Curved.Slice.time
```

Hypotheses:

- `h : ∀ l ∈ Set.uIcc s t, (∀ (i j : PhyslibElectromagnetism.Curved.Idx), F l i j = -F l j i) ∧ PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q (PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q) (F l) u a l`
- `hw : IntervalIntegrable (fun l => PhyslibElectromagnetism.Curved.RadiationReaction.work q (F l) (u l)) MeasureTheory.volume s t`
- `hp : IntervalIntegrable (fun l => PhyslibElectromagnetism.Curved.RadiationReaction.power q (a l) * u l PhyslibElectromagnetism.Curved.Slice.time) MeasureTheory.volume s t`
