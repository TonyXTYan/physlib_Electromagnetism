# Symmetrising the three-dimensional ideal magnetofluid symbol

Module `PhyslibElectromagnetism.Curved.MHDSymbol`, source [`PhyslibElectromagnetism/Curved/MHDSymbol.lean`](../../../PhyslibElectromagnetism/Curved/MHDSymbol.lean).

Freeze an orthonormal frame at a comoving event. Use the local pressure
and entropy transport equations of Magnetofluid, the inertia and tension
derived from total stress, and the induction flux. Drop the term
proportional to magnetic divergence by the Gauss constraint. This
symmetric extension propagates that constraint.

### `PhyslibElectromagnetism.Curved.MHD.Background`

A physical rest state. w is fluid enthalpy density, k is the
adiabatic bulk modulus (γp for a gamma-law gas). The sound speed
squared k/w lies strictly between zero and one.

```lean
structure PhyslibElectromagnetism.Curved.MHD.Background : Type
```

Definition:

```lean
structure Background where
  w : ℝ
  k : ℝ
  B : Vec
  positive : 0 < k
  causal : k < w
```

### `PhyslibElectromagnetism.Curved.MHD.Amplitude`

Pressure, velocity, magnetic field and specific entropy increments.

```lean
structure PhyslibElectromagnetism.Curved.MHD.Amplitude : Type
```

Definition:

```lean
structure Amplitude where
  p : ℝ
  v : Vec
  b : Vec
  s : ℝ
```

### `PhyslibElectromagnetism.Curved.MHD.Active`

Nontrivial characteristic amplitude, including the entropy mode.

```lean
def PhyslibElectromagnetism.Curved.MHD.Active (A : PhyslibElectromagnetism.Curved.MHD.Amplitude) : Prop
```

Definition:

```lean
def Active (A : Amplitude) := A.p ≠ 0 ∨ A.v ≠ 0 ∨ A.b ≠ 0 ∨ A.s ≠ 0
```

### `PhyslibElectromagnetism.Curved.MHD.gas`

Every γ = 2 gas with positive rest density and pressure admits
such a background, at any magnetic strength.

```lean
def PhyslibElectromagnetism.Curved.MHD.gas {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p)
  (B : PhyslibElectromagnetism.Curved.MHD.Vec) : PhyslibElectromagnetism.Curved.MHD.Background
```

Definition:

```lean
def gas {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (B : Vec) : Background :=
  ⟨ρ+2*p, 2*p, B, by positivity, by linarith⟩
```

### `PhyslibElectromagnetism.Curved.MHD.Mode`

Plane-wave system in the rest frame. The momentum and Faraday
terms are those from the first variations of the physical fluxes.

```lean
def PhyslibElectromagnetism.Curved.MHD.Mode (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec) (A : PhyslibElectromagnetism.Curved.MHD.Amplitude)
  (σ : ℝ) : Prop
```

Definition:

```lean
def Mode (U : Background) (n : Vec) (A : Amplitude) (σ : ℝ) :=
  σ * A.p = U.k * (n ⬝ᵥ A.v) ∧
  (∀ j, σ * inertia U.w U.B A.v j = force U.B n A.p A.b j) ∧
  (∀ j, σ * A.b j = induction n A.v U.B j) ∧
  σ * A.s = 0
```

### `PhyslibElectromagnetism.Curved.MHD.energy`

The time form of the symmetrised system.

```lean
def PhyslibElectromagnetism.Curved.MHD.energy (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (A D : PhyslibElectromagnetism.Curved.MHD.Amplitude) : ℝ
```

Definition:

```lean
def energy (U : Background) (A D : Amplitude) :=
  A.p * D.p / U.k + U.w * (A.v ⬝ᵥ D.v) +
    ((A.v ⨯₃ U.B) ⬝ᵥ (D.v ⨯₃ U.B) + A.b ⬝ᵥ D.b) / (4*π) + A.s * D.s
```

### `PhyslibElectromagnetism.Curved.MHD.transport`

Flux form in the spatial direction n.

```lean
def PhyslibElectromagnetism.Curved.MHD.transport (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec)
  (A D : PhyslibElectromagnetism.Curved.MHD.Amplitude) : ℝ
```

Definition:

```lean
def transport (U : Background) (n : Vec) (A D : Amplitude) :=
  A.p * (n ⬝ᵥ D.v) + D.p * (n ⬝ᵥ A.v) +
    (A.b ⬝ᵥ induction n D.v U.B + D.b ⬝ᵥ induction n A.v U.B) / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.symmetric`

Symmetry of both the temporal and spatial forms in every direction.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.symmetric (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec)
  (A D : PhyslibElectromagnetism.Curved.MHD.Amplitude) :
  PhyslibElectromagnetism.Curved.MHD.energy U A D =
      PhyslibElectromagnetism.Curved.MHD.energy U D A ∧
    PhyslibElectromagnetism.Curved.MHD.transport U n A D =
      PhyslibElectromagnetism.Curved.MHD.transport U n D A
```

### `PhyslibElectromagnetism.Curved.MHD.inertia_pair`

The inertia form includes the transverse magnetic kinetic energy.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.inertia_pair (w : ℝ)
  (B v u : PhyslibElectromagnetism.Curved.MHD.Vec) :
  u ⬝ᵥ PhyslibElectromagnetism.Curved.MHD.inertia w B v =
    w * u ⬝ᵥ v + (crossProduct u) B ⬝ᵥ (crossProduct v) B / (4 * Real.pi)
```

### `PhyslibElectromagnetism.Curved.MHD.force_pair`

The magnetic force is adjoint to induction on the constraint.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.force_pair (B n : PhyslibElectromagnetism.Curved.MHD.Vec) (p : ℝ)
  (b u : PhyslibElectromagnetism.Curved.MHD.Vec) :
  u ⬝ᵥ PhyslibElectromagnetism.Curved.MHD.force B n p b =
    p * n ⬝ᵥ u + b ⬝ᵥ PhyslibElectromagnetism.Curved.MHD.induction n u B / (4 * Real.pi)
```

### `PhyslibElectromagnetism.Curved.MHD.Mode.test`

Testing the principal equations against arbitrary perturbations
gives the symmetric generalised eigenvalue system.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Mode.test {U : PhyslibElectromagnetism.Curved.MHD.Background}
  {n : PhyslibElectromagnetism.Curved.MHD.Vec} {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  {σ : ℝ} (h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ)
  (D : PhyslibElectromagnetism.Curved.MHD.Amplitude) :
  σ * PhyslibElectromagnetism.Curved.MHD.energy U D A =
    PhyslibElectromagnetism.Curved.MHD.transport U n D A
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ`

### `PhyslibElectromagnetism.Curved.MHD.Mode.gauss`

Magnetic Gauss propagates. Every nonstationary mode automatically
has transverse magnetic perturbation.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Mode.gauss {U : PhyslibElectromagnetism.Curved.MHD.Background}
  {n : PhyslibElectromagnetism.Curved.MHD.Vec} {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  {σ : ℝ} (h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ) : σ * n ⬝ᵥ A.b = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ`
