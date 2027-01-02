# Energy and Euler equations for an ideal magnetofluid on a curved chart

Module `PhyslibElectromagnetism.Curved.Magnetofluid`, source [`PhyslibElectromagnetism/Curved/Magnetofluid.lean`](../../../PhyslibElectromagnetism/Curved/Magnetofluid.lean).

Use signature (−,+,+,+), Gaussian charge and G = c = 1. The input fluid
variables are rest-frame energy density (including rest mass), pressure
and covariant four-velocity. No symmetry of the coordinate metric is
required beyond metric symmetry itself.

The proof starts from stationary Maxwell action, local conservation of
total stress, normalisation and zero comoving electric field. We derive
both the energy equation and the projected Euler equation. Baryon
conservation and an equation of state are independent fluid data.

### `PhyslibElectromagnetism.Curved.Magnetofluid.velocity`

Four-velocity with the index raised.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.velocity (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def velocity (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3) (i : Idx) : ℝ :=
  ∑ a, C.ginvComp x i a * u x a
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.along`

Directional derivative of a scalar along the fluid flow.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.along (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (f : SpaceTime → ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def along (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (f : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ i, velocity C u x i * ∂_ i f x
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.expansion`

Expansion ∇ᵢuⁱ of the fluid in volume coordinates.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.expansion (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime) : ℝ
```

Definition:

```lean
def expansion (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3) : ℝ :=
  (∑ i, ∂_ i (fun y => weight C y * velocity C u y i) x) / weight C x
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.acceleration`

Covariant acceleration uⁱ∇ᵢuⱼ. The connection term is written using
the inverse metric as justified by `acceleration_connection`.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.acceleration (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def acceleration (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3)
    (j : Idx) : ℝ :=
  along C u (fun y => u y j) x - work C x (fun a b => u x a * u x b) j
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.matter`

Covariant perfect-fluid stress, excluding the electromagnetic field.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.matter (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (e p : SpaceTime → ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def matter (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : Tensor :=
  Fluid.perfect (C.gComp x) (u x) (e x) (p x)
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.acceleration_connection`

The metric work correction in the acceleration is the ordinary
Levi-Civita correction for a covector.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.acceleration_connection
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {u : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Magnetofluid.acceleration C u x j =
    ∑ i,
      PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x i *
        (SpaceTime.deriv i (fun y => u y j) x - ∑ k, C.christoffel x k j i * u x k)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`

### `PhyslibElectromagnetism.Curved.Magnetofluid.unit_derivative`

Differentiating uⁱuᵢ = −1 gives the connection term contracted against
the velocity dyad.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.unit_derivative {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (hn :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ i,
      PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x i *
        SpaceTime.deriv j (fun y => u y i) x =
    PhyslibElectromagnetism.Curved.Gravity.work C x (fun a b => u x a * u x b) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hn : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`

### `PhyslibElectromagnetism.Curved.Magnetofluid.orthogonal`

Four-acceleration is orthogonal to a unit timelike flow.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.orthogonal {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (hn :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1) :
  ∑ j,
      PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x j *
        PhyslibElectromagnetism.Curved.Magnetofluid.acceleration C u x j =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hn : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`

### `PhyslibElectromagnetism.Curved.Magnetofluid.transport`

Product rule for a scalar transported by the densitised velocity.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.transport {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  {f : SpaceTime → ℝ} (df : DifferentiableAt ℝ f x) :
  ∑ i,
      SpaceTime.deriv i
        (fun y =>
          PhyslibElectromagnetism.Curved.Gravity.weight C y *
              PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i *
            f y)
        x =
    PhyslibElectromagnetism.Curved.Gravity.weight C x *
      (PhyslibElectromagnetism.Curved.Magnetofluid.expansion C u x * f x +
        PhyslibElectromagnetism.Curved.Magnetofluid.along C u f x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `df : DifferentiableAt ℝ f x`

### `PhyslibElectromagnetism.Curved.Magnetofluid.energy`

Energy equation residual in the fluid frame.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.energy (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (e p : SpaceTime → ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def energy (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  along C u e x + (e x + p x) * expansion C u x
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.euler`

Enthalpy times acceleration plus the rest-space pressure gradient.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.euler (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (e p : SpaceTime → ℝ) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def euler (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (j : Idx) : ℝ :=
  (e x + p x) * acceleration C u x j + ∂_ j p x + u x j * along C u p x
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.split_transfer`

The complete covariant divergence of the perfect-fluid stress
separates into a spatial component and a component along the flow.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.split_transfer {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p : SpaceTime → ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (de : DifferentiableAt ℝ e x) (dp : DifferentiableAt ℝ p x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Gravity.transfer C
      (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p) x j =
    PhyslibElectromagnetism.Curved.Gravity.weight C x *
      (PhyslibElectromagnetism.Curved.Magnetofluid.euler C u e p x j +
        u x j * PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `de : DifferentiableAt ℝ e x`
- `dp : DifferentiableAt ℝ p x`

### `PhyslibElectromagnetism.Curved.Magnetofluid.euler_spatial`

The Euler left side is spatial with respect to the flow.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.euler_spatial {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (hn :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1)
  (e p : SpaceTime → ℝ) :
  ∑ j,
      PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x j *
        PhyslibElectromagnetism.Curved.Magnetofluid.euler C u e p x j =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hn : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`

### `PhyslibElectromagnetism.Curved.Magnetofluid.energy_transfer`

A Lorentz force with a possible comoving electric field. The time
projection is the negative of the power contraction for signature −+++.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.energy_transfer {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p : SpaceTime → ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (hn :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1)
  (de : DifferentiableAt ℝ e x) (dp : DifferentiableAt ℝ p x)
  {f : PhyslibElectromagnetism.Curved.Form}
  (hb :
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.Gravity.transfer C
          (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p) x j =
        PhyslibElectromagnetism.Curved.Gravity.weight C x * f j) :
  PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x =
    -∑ j, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x j * f j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hn : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`
- `de : DifferentiableAt ℝ e x`
- `dp : DifferentiableAt ℝ p x`
- `hb : ∀ (j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.Gravity.transfer C (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p) x j = PhyslibElectromagnetism.Curved.Gravity.weight C x * f j`

### `PhyslibElectromagnetism.Curved.Magnetofluid.conserved_iff_dynamics`

For an ideal fluid, total stress conservation is equivalent to both
the unheated energy equation and the forced spatial Euler equation.
All metric derivatives and pressure projection terms are included.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.conserved_iff_dynamics
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p : SpaceTime → ℝ}
  {A J : SpaceTime → PhyslibElectromagnetism.Curved.Form} {U : Set SpaceTime}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (hr :
    PhyslibElectromagnetism.Curved.RegularAction U (PhyslibElectromagnetism.Curved.Gravity.weight C)
      C.ginvComp (PhyslibElectromagnetism.Curved.field A) J)
  (ha :
    PhyslibElectromagnetism.Curved.stationary U (PhyslibElectromagnetism.Curved.Gravity.weight C)
      C.ginvComp (PhyslibElectromagnetism.Curved.field A) J)
  (hx : x ∈ U) (hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (hn :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1)
  (de : DifferentiableAt ℝ e x) (dp : DifferentiableAt ℝ p x)
  (hi :
    PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x)
        (PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x) =
      0) :
  PhyslibElectromagnetism.Curved.Gravity.conserved C
      (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p)
      (PhyslibElectromagnetism.Curved.field A) x ↔
    PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x = 0 ∧
      ∀ (j : PhyslibElectromagnetism.Curved.Idx),
        PhyslibElectromagnetism.Curved.Magnetofluid.euler C u e p x j =
          PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x)
            (J x) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hr : PhyslibElectromagnetism.Curved.RegularAction U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `ha : PhyslibElectromagnetism.Curved.stationary U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hn : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`
- `de : DifferentiableAt ℝ e x`
- `dp : DifferentiableAt ℝ p x`
- `hi : PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x) (PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x) = 0`
