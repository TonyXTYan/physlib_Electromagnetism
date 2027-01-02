# Adiabatic evolution of a gamma-law ideal magnetofluid

Module `PhyslibElectromagnetism.Curved.Adiabatic`, source [`PhyslibElectromagnetism/Curved/Adiabatic.lean`](../../../PhyslibElectromagnetism/Curved/Adiabatic.lean).

Use signature (−,+,+,+), Gaussian charge and G = c = 1, with baryon
rest mass one. Assume baryon conservation independently of the Maxwell
action. The local equation of state is p = (γ−1)(e−n), where e includes
the baryon rest energy n. For positive n and p, the entropy variable is
log p − γ log n in fixed reference units, up to overall scale and offset.
Only smooth fluid regions are treated. No entropy condition at a shock
is inferred.

### `PhyslibElectromagnetism.Curved.Magnetofluid.continuity`

Conservation of baryon number written as a coordinate divergence.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.continuity (C : GeneralRelativity.CoordinateMetric)
  (u : SpaceTime → PhyslibElectromagnetism.Curved.Form) (n : SpaceTime → ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def continuity (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (n : SpaceTime 3 → ℝ) (x : SpaceTime 3) : Prop :=
  ∑ i, ∂_ i (fun y => weight C y * velocity C u y i * n y) x = 0
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.continuity_iff`

In the comoving frame, expansion dilutes baryon number density.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.continuity_iff {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {n : SpaceTime → ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (dn : DifferentiableAt ℝ n x) :
  PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x ↔
    PhyslibElectromagnetism.Curved.Magnetofluid.along C u n x +
        n x * PhyslibElectromagnetism.Curved.Magnetofluid.expansion C u x =
      0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `dn : DifferentiableAt ℝ n x`

### `PhyslibElectromagnetism.Curved.Magnetofluid.pressure_evolution`

Pressure evolution follows from the two transport equations and the
equation of state. The proof requires no division by γ−1.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.pressure_evolution
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p n : SpaceTime → ℝ} {γ : ℝ}
  (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
  (eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y))
  (hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x)
  (he : PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x = 0) :
  PhyslibElectromagnetism.Curved.Magnetofluid.along C u p x +
      γ * p x * PhyslibElectromagnetism.Curved.Magnetofluid.expansion C u x =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `de : DifferentiableAt ℝ e x`
- `dn : DifferentiableAt ℝ n x`
- `eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y)`
- `hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x`
- `he : PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x = 0`

### `PhyslibElectromagnetism.Curved.Magnetofluid.entropy`

An entropy variable for a gamma-law gas in fixed reference units.

```lean
def PhyslibElectromagnetism.Curved.Magnetofluid.entropy (γ : ℝ) (p n : SpaceTime → ℝ) (x : SpaceTime) :
  ℝ
```

Definition:

```lean
def entropy (γ : ℝ) (p n : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  Real.log (p x) - γ * Real.log (n x)
```

### `PhyslibElectromagnetism.Curved.Magnetofluid.adiabatic`

Exact entropy advection for a smooth ideal gamma-law flow.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.adiabatic {C : GeneralRelativity.CoordinateMetric}
  {x : SpaceTime} {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p n : SpaceTime → ℝ}
  {γ : ℝ} (h : PhyslibElectromagnetism.Curved.Gravity.Regular C x)
  (du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x)
  (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
  (eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y))
  (hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x)
  (he : PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x = 0) (hp : 0 < p x)
  (hn : 0 < n x) :
  PhyslibElectromagnetism.Curved.Magnetofluid.along C u
      (PhyslibElectromagnetism.Curved.Magnetofluid.entropy γ p n) x =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `de : DifferentiableAt ℝ e x`
- `dn : DifferentiableAt ℝ n x`
- `eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y)`
- `hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x`
- `he : PhyslibElectromagnetism.Curved.Magnetofluid.energy C u e p x = 0`
- `hp : 0 < p x`
- `hn : 0 < n x`

### `PhyslibElectromagnetism.Curved.Magnetofluid.adiabatic_of_action`

For a gamma-law fluid coupled to the field by total conservation,
stationary Maxwell action and ideal conductivity imply an adiabatic flow,
including in a time-dependent spacetime.

```lean
theorem PhyslibElectromagnetism.Curved.Magnetofluid.adiabatic_of_action
  {C : GeneralRelativity.CoordinateMetric} {x : SpaceTime}
  {u : SpaceTime → PhyslibElectromagnetism.Curved.Form} {e p n : SpaceTime → ℝ} {γ : ℝ}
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
  (hu :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1)
  (de : DifferentiableAt ℝ e x) (dn : DifferentiableAt ℝ n x)
  (hi :
    PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x)
        (PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x) =
      0)
  (ht :
    PhyslibElectromagnetism.Curved.Gravity.conserved C
      (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p)
      (PhyslibElectromagnetism.Curved.field A) x)
  (eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y))
  (hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x) (hp : 0 < p x)
  (hn : 0 < n x) :
  PhyslibElectromagnetism.Curved.Magnetofluid.along C u
      (PhyslibElectromagnetism.Curved.Magnetofluid.entropy γ p n) x =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Gravity.Regular C x`
- `hr : PhyslibElectromagnetism.Curved.RegularAction U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `ha : PhyslibElectromagnetism.Curved.stationary U (PhyslibElectromagnetism.Curved.Gravity.weight C) C.ginvComp (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`
- `du : ∀ (i : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => u y i) x`
- `hu : ∀ᶠ (y : SpaceTime) in nhds x, ∑ i, PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u y i * u y i = -1`
- `de : DifferentiableAt ℝ e x`
- `dn : DifferentiableAt ℝ n x`
- `hi : PhyslibElectromagnetism.Curved.Plasma.force (PhyslibElectromagnetism.Curved.field A x) (PhyslibElectromagnetism.Curved.Magnetofluid.velocity C u x) = 0`
- `ht : PhyslibElectromagnetism.Curved.Gravity.conserved C (PhyslibElectromagnetism.Curved.Magnetofluid.matter C u e p) (PhyslibElectromagnetism.Curved.field A) x`
- `eos : ∀ᶠ (y : SpaceTime) in nhds x, p y = (γ - 1) * (e y - n y)`
- `hb : PhyslibElectromagnetism.Curved.Magnetofluid.continuity C u n x`
- `hp : 0 < p x`
- `hn : 0 < n x`
