# Axisymmetric Bianchi I with an ideal magnetofluid

Module `PhyslibElectromagnetism.Curved.Bianchi`, source [`PhyslibElectromagnetism/Curved/Bianchi.lean`](../../../PhyslibElectromagnetism/Curved/Bianchi.lean).

Use c = G = 1, unit baryon rest mass, Gaussian charge and signature
(−,+,+,+). A field pointing along z contributes positive transverse
pressure and longitudinal tension. The two expansion rates therefore
evolve differently. Use the spatial Einstein equations as evolution
equations and propagate the temporal constraint separately.

The polynomial system below uses no division by the expansion rates
or by the magnetic field. The fluid pressure is (γ−1)U, where U is
the internal energy density. The coordinate calculation checks this
reduction against the spacetime equations.

### `PhyslibElectromagnetism.Curved.Bianchi.State`

Proper-time data in order A, D, H, K, n, U, B. The metric is
diag(−1,A²,A²,D²). H and K are the logarithmic derivatives of A and D,
and B is signed magnetic strength in the fluid rest frame.

```lean
abbrev PhyslibElectromagnetism.Curved.Bianchi.State : Type
```

Definition:

```lean
abbrev State := Fin 7 → ℝ
```

### `PhyslibElectromagnetism.Curved.Bianchi.Physical`

Positive scale factors, baryon density and internal energy.
Neither expansion nor the sign of the field is restricted.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.Physical (x : PhyslibElectromagnetism.Curved.Bianchi.State) :
  Prop
```

Definition:

```lean
def Physical (x : State) : Prop := 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 4 ∧ 0 < x 5
```

### `PhyslibElectromagnetism.Curved.Bianchi.volume`

Comoving coordinate volume per unit coordinate cell.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.volume (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def volume (x : State) := x 0 ^ 2 * x 1
```

### `PhyslibElectromagnetism.Curved.Bianchi.theta`

Fluid expansion in proper time.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.theta (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def theta (x : State) := 2*x 2 + x 3
```

### `PhyslibElectromagnetism.Curved.Bianchi.pressure`

Gamma-law thermal pressure.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.pressure (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def pressure (γ : ℝ) (x : State) := (γ - 1) * x 5
```

### `PhyslibElectromagnetism.Curved.Bianchi.energy`

Proper energy density, including the baryon rest energy.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.energy (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def energy (x : State) := x 4 + x 5
```

### `PhyslibElectromagnetism.Curved.Bianchi.gas`

The material equation of state uses the same total energy convention
as the comoving energy and entropy equations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.gas (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) :
  PhyslibElectromagnetism.Curved.Bianchi.pressure γ x =
    (γ - 1) * (PhyslibElectromagnetism.Curved.Bianchi.energy x - x 4)
```

### `PhyslibElectromagnetism.Curved.Bianchi.constraint`

Einstein Hamiltonian constraint residual G₀₀ − 8π T₀₀, including
the Maxwell energy density B²/(8π).

```lean
def PhyslibElectromagnetism.Curved.Bianchi.constraint
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def constraint (x : State) :=
  x 2 ^ 2 + 2*x 2*x 3 - 8*Real.pi * energy x - x 6 ^ 2
```

### `PhyslibElectromagnetism.Curved.Bianchi.dh`

Change of transverse expansion as determined by longitudinal stress.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.dh (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def dh (γ : ℝ) (x : State) :=
  (-3 * x 2 ^ 2 - 8*Real.pi * pressure γ x + x 6 ^ 2) / 2
```

### `PhyslibElectromagnetism.Curved.Bianchi.dk`

Change of axial expansion from the transverse stress.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.dk (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : ℝ
```

Definition:

```lean
def dk (γ : ℝ) (x : State) :=
  -dh γ x - x 2 ^ 2 - x 2*x 3 - x 3 ^ 2 - 8*Real.pi * pressure γ x - x 6 ^ 2
```

### `PhyslibElectromagnetism.Curved.Bianchi.rhs`

Einstein evolution, baryon and energy balance, and ideal induction.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.rhs (γ : ℝ)
  (x : PhyslibElectromagnetism.Curved.Bianchi.State) : PhyslibElectromagnetism.Curved.Bianchi.State
```

Definition:

```lean
def rhs (γ : ℝ) (x : State) : State :=
  ![x 2*x 0, x 3*x 1, dh γ x, dk γ x, -theta x*x 4, -γ*theta x*x 5, -2*x 2*x 6]
```

### `PhyslibElectromagnetism.Curved.Bianchi.Evolves`

Differential equation at a proper time.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.Evolves (γ : ℝ)
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (t : ℝ) : Prop
```

Definition:

```lean
def Evolves (γ : ℝ) (f : ℝ → State) (t : ℝ) :=
  HasDerivAt f (rhs γ (f t)) t
```

### `PhyslibElectromagnetism.Curved.Bianchi.smooth`

The autonomous vector field is C¹ for all real data.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.smooth (γ : ℝ) :
  ContDiff ℝ 1 (PhyslibElectromagnetism.Curved.Bianchi.rhs γ)
```

### `PhyslibElectromagnetism.Curved.Bianchi.physical_open`

The positive domain is open in the state norm.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.physical_open :
  IsOpen {x | PhyslibElectromagnetism.Curved.Bianchi.Physical x}
```

### `PhyslibElectromagnetism.Curved.Bianchi.evolves_iff`

The seven scalar equations are the components of the Banach-space
derivative used by the existence and uniqueness argument.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.evolves_iff {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} :
  PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t ↔
    HasDerivAt (fun s => f s 0) (f t 2 * f t 0) t ∧
      HasDerivAt (fun s => f s 1) (f t 3 * f t 1) t ∧
        HasDerivAt (fun s => f s 2) (PhyslibElectromagnetism.Curved.Bianchi.dh γ (f t)) t ∧
          HasDerivAt (fun s => f s 3) (PhyslibElectromagnetism.Curved.Bianchi.dk γ (f t)) t ∧
            HasDerivAt (fun s => f s 4)
                (-PhyslibElectromagnetism.Curved.Bianchi.theta (f t) * f t 4) t ∧
              HasDerivAt (fun s => f s 5)
                  (-γ * PhyslibElectromagnetism.Curved.Bianchi.theta (f t) * f t 5) t ∧
                HasDerivAt (fun s => f s 6) (-2 * f t 2 * f t 6) t
```

### `PhyslibElectromagnetism.Curved.Bianchi.volume_rate`

Volume expansion from the two scale factor equations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.volume_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Bianchi.volume (f s))
    (PhyslibElectromagnetism.Curved.Bianchi.theta (f t) *
      PhyslibElectromagnetism.Curved.Bianchi.volume (f t))
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.energy_rate`

Unforced fluid energy equation from baryon and internal energy evolution.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.energy_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Bianchi.energy (f s))
    (-(PhyslibElectromagnetism.Curved.Bianchi.energy (f t) +
          PhyslibElectromagnetism.Curved.Bianchi.pressure γ (f t)) *
      PhyslibElectromagnetism.Curved.Bianchi.theta (f t))
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.constraint_rate`

Constraint propagation is homogeneous even for data which violate
the initial constraint.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.constraint_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Bianchi.constraint (f s))
    (-PhyslibElectromagnetism.Curved.Bianchi.theta (f t) *
      PhyslibElectromagnetism.Curved.Bianchi.constraint (f t))
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.baryon_rate`

Baryons per coordinate cell are conserved.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.baryon_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Curved.Bianchi.volume (f s) * f s 4) 0 t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.flux_rate`

The magnetic flux through every comoving coordinate square is frozen.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.flux_rate {γ t : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  HasDerivAt (fun s => f s 0 ^ 2 * f s 6) 0 t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.conservation`

Weighted Hamiltonian residual, baryon count and frozen magnetic
flux have their initial values on the whole solution interval.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.conservation {γ t a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s)
  (h₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
  PhyslibElectromagnetism.Curved.Bianchi.volume (f t) *
        PhyslibElectromagnetism.Curved.Bianchi.constraint (f t) =
      PhyslibElectromagnetism.Curved.Bianchi.volume (f t₀) *
        PhyslibElectromagnetism.Curved.Bianchi.constraint (f t₀) ∧
    PhyslibElectromagnetism.Curved.Bianchi.volume (f t) * f t 4 =
        PhyslibElectromagnetism.Curved.Bianchi.volume (f t₀) * f t₀ 4 ∧
      f t 0 ^ 2 * f t 6 = f t₀ 0 ^ 2 * f t₀ 6
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `ht : t ∈ Set.Ioo a b`

### `PhyslibElectromagnetism.Curved.Bianchi.propagate`

Only one initial Hamiltonian condition is needed.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.propagate {γ t a b t₀ : ℝ}
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s)
  (h₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t))
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint (f t₀) = 0) :
  PhyslibElectromagnetism.Curved.Bianchi.constraint (f t) = 0
```

Hypotheses:

- `hf : ∀ s ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f s`
- `h₀ : t₀ ∈ Set.Ioo a b`
- `ht : t ∈ Set.Ioo a b`
- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f t)`
- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint (f t₀) = 0`
