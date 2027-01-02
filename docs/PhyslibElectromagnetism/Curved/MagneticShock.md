# Perpendicular relativistic magnetofluid shocks

Module `PhyslibElectromagnetism.Curved.MagneticShock`, source [`PhyslibElectromagnetism/Curved/MagneticShock.lean`](../../../PhyslibElectromagnetism/Curved/MagneticShock.lean).

Consider a planar discontinuity at rest in an orthonormal frame. Flow
is normal (along x), with comoving field b along z. Use c = 1, unit
baryon mass, signature (−,+,+,+) and Gaussian electromagnetic units.
Derive the jump laws from weak baryon, Faraday and total stress balance.
The tangential magnetic field may jump, allowing a sheet current.

### `PhyslibElectromagnetism.Curved.Shock.State`

Constant proper state with positive baryon density, positive pressure
and future unit four-velocity (w,u,0,0). The energy e includes rest mass.

```lean
structure PhyslibElectromagnetism.Curved.Shock.State : Type
```

Definition:

```lean
structure State where
  n : ℝ
  e : ℝ
  p : ℝ
  b : ℝ
  w : ℝ
  u : ℝ
  density_pos : 0 < n
  pressure_pos : 0 < p
  future : 0 < w
  unit : w^2 = 1 + u^2
```

### `PhyslibElectromagnetism.Curved.Shock.State.velocity`

Contravariant four-velocity.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.velocity (S : PhyslibElectromagnetism.Curved.Shock.State)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def velocity (i : Idx) : ℝ := if i = T₀ then S.w else if i = X₁ then S.u else 0
```

### `PhyslibElectromagnetism.Curved.Shock.State.covelocity`

Lowered four-velocity in the orthonormal shock frame.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.covelocity
  (S : PhyslibElectromagnetism.Curved.Shock.State) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def covelocity (i : Idx) : ℝ := if i = T₀ then -S.w else if i = X₁ then S.u else 0
```

### `PhyslibElectromagnetism.Curved.Shock.State.twoForm`

Ideal field with B_z = wb and E_y = ub in this frame.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.twoForm (S : PhyslibElectromagnetism.Curved.Shock.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def twoForm (i j : Idx) : ℝ :=
  let A (k : Idx) := if k = T₀ then -S.u*S.b else if k = X₁ then S.w*S.b else 0
  (if j = Y₂ then A i else 0) - (if i = Y₂ then A j else 0)
```

### `PhyslibElectromagnetism.Curved.Shock.State.total`

Total covariant fluid plus Maxwell stress from the two constitutive laws.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.total (S : PhyslibElectromagnetism.Curved.Shock.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def total (i j : Idx) :=
  perfect eta S.covelocity S.e S.p i j + stress eta eta S.twoForm i j
```

### `PhyslibElectromagnetism.Curved.Shock.State.baryons`

Baryon current.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.baryons
  (S : PhyslibElectromagnetism.Curved.Shock.State) : PhyslibElectromagnetism.Curved.Shock.Current
```

Definition:

```lean
def baryons : Current := ⟨S.n*S.w, S.n*S.u⟩
```

### `PhyslibElectromagnetism.Curved.Shock.State.induction`

Faraday current for the z component of the magnetic field.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.induction
  (S : PhyslibElectromagnetism.Curved.Shock.State) : PhyslibElectromagnetism.Curved.Shock.Current
```

Definition:

```lean
def induction : Current := ⟨S.twoForm X₁ Y₂, S.twoForm Y₂ T₀⟩
```

### `PhyslibElectromagnetism.Curved.Shock.State.stressCurrent`

Mixed stress component Tⁱⱼ as a current in t and x.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.stressCurrent
  (S : PhyslibElectromagnetism.Curved.Shock.State) (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Shock.Current
```

Definition:

```lean
def stressCurrent (j : Idx) : Current := ⟨-S.total T₀ j, S.total X₁ j⟩
```

### `PhyslibElectromagnetism.Curved.Shock.State.mass`

Baryon flux in the shock frame.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.mass (S : PhyslibElectromagnetism.Curved.Shock.State) : ℝ
```

Definition:

```lean
def mass := S.n*S.u
```

### `PhyslibElectromagnetism.Curved.Shock.State.pressure`

Thermal plus magnetic pressure.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.pressure
  (S : PhyslibElectromagnetism.Curved.Shock.State) : ℝ
```

Definition:

```lean
def pressure := S.p + S.b^2/(8*Real.pi)
```

### `PhyslibElectromagnetism.Curved.Shock.State.enthalpy`

Total enthalpy per baryon for perpendicular propagation.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.enthalpy
  (S : PhyslibElectromagnetism.Curved.Shock.State) : ℝ
```

Definition:

```lean
def enthalpy := (S.e + S.p + S.b^2/(4*Real.pi)) / S.n
```

### `PhyslibElectromagnetism.Curved.Shock.State.specific`

Advected entropy variable of the gamma-law fluid in fixed units.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.specific (S : PhyslibElectromagnetism.Curved.Shock.State)
  (γ : ℝ) : ℝ
```

Definition:

```lean
def specific (γ : ℝ) :=
  Magnetofluid.entropy γ (fun _ => S.p) (fun _ => S.n) 0
```

### `PhyslibElectromagnetism.Curved.Shock.State.entropyCurrent`

Entropy carried by the baryon current.

```lean
def PhyslibElectromagnetism.Curved.Shock.State.entropyCurrent
  (S : PhyslibElectromagnetism.Curved.Shock.State) (γ : ℝ) :
  PhyslibElectromagnetism.Curved.Shock.Current
```

Definition:

```lean
def entropyCurrent (γ : ℝ) : Current :=
  ⟨S.n*S.w*S.specific γ, S.mass*S.specific γ⟩
```

### `PhyslibElectromagnetism.Curved.Shock.State.normalised`

The orthonormal metric lowers velocity and its squared norm is −1.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.State.normalised
  (S : PhyslibElectromagnetism.Curved.Shock.State) :
  (∀ (i : PhyslibElectromagnetism.Curved.Idx),
      ∑ j, PhyslibElectromagnetism.Curved.Fluid.eta i j * S.velocity j = S.covelocity i) ∧
    ∑ i, S.covelocity i * S.velocity i = -1
```

### `PhyslibElectromagnetism.Curved.Shock.State.ideal`

The ideal condition follows from the two-form, including the time equation.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.State.ideal (S : PhyslibElectromagnetism.Curved.Shock.State) :
  PhyslibElectromagnetism.Curved.Plasma.force S.twoForm S.velocity = 0
```

### `PhyslibElectromagnetism.Curved.Shock.State.square`

The invariant FᵢⱼFⁱʲ is twice the squared comoving field.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.State.square (S : PhyslibElectromagnetism.Curved.Shock.State) :
  PhyslibElectromagnetism.Curved.invariant PhyslibElectromagnetism.Curved.Fluid.eta S.twoForm =
    2 * S.b ^ 2
```

### `PhyslibElectromagnetism.Curved.Shock.State.stress_flux`

The flux of the complete stress tensor in each conservation equation.
For j = 0 this is minus the energy flux, since j is a lower index.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.State.stress_flux
  (S : PhyslibElectromagnetism.Curved.Shock.State) (j : PhyslibElectromagnetism.Curved.Idx) :
  (S.stressCurrent j).normal 0 =
    if j = Sum.inl 0 then -(S.mass * S.enthalpy * S.w)
    else if j = Sum.inr 0 then S.mass * S.enthalpy * S.u + S.pressure else 0
```

### `PhyslibElectromagnetism.Curved.Shock.balances`

Impose the three families of conservation laws weakly, before
simplifying the current components.

```lean
def PhyslibElectromagnetism.Curved.Shock.balances (L R : PhyslibElectromagnetism.Curved.Shock.State) :
  Prop
```

Definition:

```lean
def balances (L R : State) : Prop :=
  weak 0 L.baryons R.baryons ∧ weak 0 L.induction R.induction ∧
  ∀ j, weak 0 (L.stressCurrent j) (R.stressCurrent j)
```

### `PhyslibElectromagnetism.Curved.Shock.balances_iff`

Four scalar jump conditions are necessary and sufficient for all
the weak balances. There is no division by the normal velocity.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.balances_iff
  (L R : PhyslibElectromagnetism.Curved.Shock.State) :
  PhyslibElectromagnetism.Curved.Shock.balances L R ↔
    R.mass = L.mass ∧
      R.u * R.b = L.u * L.b ∧
        R.mass * R.enthalpy * R.w = L.mass * L.enthalpy * L.w ∧
          R.mass * R.enthalpy * R.u + R.pressure = L.mass * L.enthalpy * L.u + L.pressure
```

### `PhyslibElectromagnetism.Curved.Shock.transmitted`

For nonzero mass flux the comoving magnetic field per baryon
and the energy per baryon are both transmitted unchanged.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.transmitted {L R : PhyslibElectromagnetism.Curved.Shock.State}
  (h : PhyslibElectromagnetism.Curved.Shock.balances L R) (hj : L.mass ≠ 0) :
  R.b / R.n = L.b / L.n ∧ R.enthalpy * R.w = L.enthalpy * L.w
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.balances L R`
- `hj : L.mass ≠ 0`

### `PhyslibElectromagnetism.Curved.Shock.taub`

Relativistic Taub adiabat with total pressure and specific enthalpy.
It follows from the weak equations and the unit four-velocities.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.taub {L R : PhyslibElectromagnetism.Curved.Shock.State}
  (h : PhyslibElectromagnetism.Curved.Shock.balances L R) (hj : L.mass ≠ 0) :
  R.enthalpy ^ 2 - L.enthalpy ^ 2 =
    (R.pressure - L.pressure) * (R.enthalpy / R.n + L.enthalpy / L.n)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.balances L R`
- `hj : L.mass ≠ 0`

### `PhyslibElectromagnetism.Curved.Shock.entropy_iff`

Positive baryon flow from left to right turns nonnegative entropy
production into the downstream entropy condition.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.entropy_iff {L R : PhyslibElectromagnetism.Curved.Shock.State}
  (h : PhyslibElectromagnetism.Curved.Shock.balances L R) (hj : 0 < L.mass) (γ : ℝ) :
  PhyslibElectromagnetism.Curved.Shock.production 0 (L.entropyCurrent γ) (R.entropyCurrent γ) ↔
    L.specific γ ≤ R.specific γ
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.balances L R`
- `hj : 0 < L.mass`
