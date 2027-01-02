# Resonant dipole coupling and repeated interactions

Module `PhyslibElectromagnetism.Optics.Microscopic`, source [`PhyslibElectromagnetism/Optics/Microscopic.lean`](../../../PhyslibElectromagnetism/Optics/Microscopic.lean).

Time is in seconds, angular frequencies and rates in s⁻¹. The two-level
Hamiltonian in units of ℏ is diag(ω,0) + 2b cos(ωt) σᵧ. This is a classical
monochromatic field at the atom, with the dipole phase chosen to agree with
the real resonant sector of `Laser.generator`. The drive is constant in
amplitude. In the resonant doublet convention of QMKitChecks.Cavity,
the corresponding half Rabi frequency is b = g√(n+1).

The plane wave calculation and oscillatory correction adapt the strategy of
PhyslibQuantumMechanics.Dynamics.BraggLadder (Tony Yan, Apache 2.0),
here for two temporal sidebands instead of the momentum ladder.

### `PhyslibElectromagnetism.Laser.Microscopic.phase`

Unit phasor of angular frequency w.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.phase (w t : ℝ) : ℂ
```

Definition:

```lean
def phase (w t : ℝ) : ℂ := Complex.exp (I * w * t)
```

### `PhyslibElectromagnetism.Laser.Microscopic.Dipole`

Schrödinger equation for the lab amplitudes (excited first) of
a resonantly driven dipole, before any rotating-wave approximation.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.Dipole (ω b : ℝ) (a y : ℝ → ℂ) (t : ℝ) : Prop
```

Definition:

```lean
def Dipole (ω b : ℝ) (a y : ℝ → ℂ) (t : ℝ) : Prop :=
  HasDerivAt a (-I * ω * a t - b * (2 * Real.cos (ω*t) : ℂ) * y t) t ∧
  HasDerivAt y (b * (2 * Real.cos (ω*t) : ℂ) * a t) t
```

### `PhyslibElectromagnetism.Laser.Microscopic.hamiltonian`

Two levels coupled by the electric dipole interaction in a phase
convention with dipole operator −d σᵧ. H in J, d in C m, E in V/m.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.hamiltonian (ℏ ω : ℝ) (d E : EuclideanSpace ℝ (Fin 3)) :
  Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def hamiltonian (ℏ ω : ℝ) (d E : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ℏ * ω, -I * inner ℝ d E; I * inner ℝ d E, 0]
```

### `PhyslibElectromagnetism.Laser.Microscopic.of_schrodinger`

Evaluate iℏψ′ = Hψ at a fixed atom in a three-dimensional electric
field with local quadratures A,B, as in Maxwell3D.instant. Choose the
time origin so the sine quadrature has zero projection on the dipole
(e.g. B = 0). The resulting half Rabi rate is d·A/(2ℏ).

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.of_schrodinger {ℏ ω t : ℝ} (hℏ : 0 < ℏ)
  {d A B : EuclideanSpace ℝ (Fin 3)} (hs : inner ℝ d B = 0) {ψ : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ}
  (hv : HasDerivAt ψ v t)
  (h :
    (Complex.I * ↑ℏ) • v =
      (PhyslibElectromagnetism.Laser.Microscopic.hamiltonian ℏ ω d
            (Real.cos (ω * t) • A + Real.sin (ω * t) • B)).mulVec
        (ψ t)) :
  PhyslibElectromagnetism.Laser.Microscopic.Dipole ω (inner ℝ d A / (2 * ℏ)) (fun s => ψ s 0)
    (fun s => ψ s 1) t
```

Hypotheses:

- `hℏ : 0 < ℏ`
- `hs : inner ℝ d B = 0`
- `hv : HasDerivAt ψ v t`
- `h : (Complex.I * ↑ℏ) • v = (PhyslibElectromagnetism.Laser.Microscopic.hamiltonian ℏ ω d (Real.cos (ω * t) • A + Real.sin (ω * t) • B)).mulVec (ψ t)`

### `PhyslibElectromagnetism.Laser.Microscopic.interaction`

Exact equations in the interaction picture, including both fast terms.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.interaction {ω b t : ℝ} {a y : ℝ → ℂ}
  (h : PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t) :
  have x := fun s => PhyslibElectromagnetism.Laser.Microscopic.phase ω s * a s;
  HasDerivAt x (-↑b * (1 + PhyslibElectromagnetism.Laser.Microscopic.phase (2 * ω) t) * y t) t ∧
    HasDerivAt y (↑b * (1 + PhyslibElectromagnetism.Laser.Microscopic.phase (-(2 * ω)) t) * x t) t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t`

### `PhyslibElectromagnetism.Laser.Microscopic.conservation`

Probability is conserved on any interval carrying a differentiable
lab solution. No assumption of unit norm at later times is needed.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.conservation {ω b T : ℝ} {a y : ℝ → ℂ} (hT : 0 ≤ T)
  (h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t) :
  ‖a T‖ ^ 2 + ‖y T‖ ^ 2 = ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2
```

Hypotheses:

- `hT : 0 ≤ T`
- `h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t`

### `PhyslibElectromagnetism.Laser.Microscopic.Rotating`

Amplitudes of the resonant rotating-wave approximation, in the
interaction picture. For instance x = cos(bt), y = sin(bt).

```lean
def PhyslibElectromagnetism.Laser.Microscopic.Rotating (b : ℝ) (x y : ℝ → ℂ) (t : ℝ) : Prop
```

Definition:

```lean
def Rotating (b : ℝ) (x y : ℝ → ℂ) (t : ℝ) : Prop :=
  HasDerivAt x (-(b : ℂ) * y t) t ∧ HasDerivAt y ((b : ℂ) * x t) t
```

### `PhyslibElectromagnetism.Laser.Microscopic.rotating_error`

Error for either circular combination of the amplitudes (σ = ±i).
Assume a normalised lab solution and a rotating-wave solution with matching
initial data through time T ≥ 0. For a positive transition frequency the
bound divided by 2ω vanishes at fixed b,T as ω increases. No damping or
bath approximation enters this estimate.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.rotating_error {σ : ℂ}
  (hs : σ = Complex.I ∨ σ = -Complex.I) {ω b T : ℝ} (hT : 0 ≤ T) {a y z w : ℝ → ℂ}
  (h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t)
  (hw : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Rotating b z w t)
  (h0 : ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2 = 1) (hz : z 0 = a 0) (hy : w 0 = y 0) :
  |2 * ω| * ‖PhyslibElectromagnetism.Laser.Microscopic.phase ω T * a T - z T + σ * (y T - w T)‖ ≤
    4 * |b| + 6 * b ^ 2 * T
```

Hypotheses:

- `hs : σ = Complex.I ∨ σ = -Complex.I`
- `hT : 0 ≤ T`
- `h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t`
- `hw : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Rotating b z w t`
- `h0 : ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2 = 1`
- `hz : z 0 = a 0`
- `hy : w 0 = y 0`

### `PhyslibElectromagnetism.Laser.Microscopic.doublet`

Resonant Jaynes–Cummings doublet initially excited, with the second
amplitude multiplied by i. Specialisation of QMKitChecks.Cavity.half_turn
(MIT, see LICENSE-QMKit), allowing signed coupling and zero drive.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.doublet (g : ℝ) (n : ℕ) (t : ℝ) :
  have b := g * √(↑n + 1);
  PhyslibElectromagnetism.Laser.Microscopic.Rotating b (fun s => ↑(Real.cos (b * s)))
    (fun s => ↑(Real.sin (b * s))) t
```

### `PhyslibElectromagnetism.Laser.Microscopic.excitation_error`

For an initially excited dipole, the measured excited fraction stays
within (4|b|+6b²T)/ω of the QMKit resonant doublet law at matched drive b.
Here ω > 0 and T ≥ 0. This compares the driven *classical-field* model to
the doublet formula, without claiming truncation of a quantised bath.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.excitation_error {ω b T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T)
  {a y : ℝ → ℂ} (h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t)
  (ha : a 0 = 1) (hy : y 0 = 0) : |‖a T‖ ^ 2 - Real.cos (b * T) ^ 2| ≤ (4 * |b| + 6 * b ^ 2 * T) / ω
```

Hypotheses:

- `hω : 0 < ω`
- `hT : 0 ≤ T`
- `h : ∀ t ∈ Set.Icc 0 T, PhyslibElectromagnetism.Laser.Microscopic.Dipole ω b a y t`
- `ha : a 0 = 1`
- `hy : y 0 = 0`

### `PhyslibElectromagnetism.Laser.Microscopic.Op`

Real two-level operators on the resonant meridian.

```lean
abbrev PhyslibElectromagnetism.Laser.Microscopic.Op : Type
```

Definition:

```lean
abbrev Op := Matrix (Fin 2) (Fin 2) ℝ
```

### `PhyslibElectromagnetism.Laser.Microscopic.collision`

One collision at dimensionless exposure r = rate × duration.
This polynomial extends the reduced map to negative r for differentiation.
Only 0 ≤ r ≤ 4 is used as a physical channel.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.collision
  (J : PhyslibElectromagnetism.Laser.Microscopic.Op) (r : ℝ)
  (ρ : PhyslibElectromagnetism.Laser.Microscopic.Op) : PhyslibElectromagnetism.Laser.Microscopic.Op
```

Definition:

```lean
def collision (J : Op) (r : ℝ) (ρ : Op) : Op :=
  let P := J.transpose * J
  let K := 1 - (r/2) • P
  K * ρ * K.transpose + (r - (r/2)^2) • (J * ρ * J.transpose)
```

### `PhyslibElectromagnetism.Laser.Microscopic.dilation`

Fresh two-state environment, initially pure. When JᵀJ is a projector
and 0 ≤ r ≤ 4, the two outgoing environment components K,L form an
isometry and tracing the environment gives exactly `collision`.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.dilation
  (J : PhyslibElectromagnetism.Laser.Microscopic.Op)
  (hJ : Matrix.transpose J * J * (Matrix.transpose J * J) = Matrix.transpose J * J) {r : ℝ}
  (hr : r ∈ Set.Icc 0 4) :
  ∃ K L,
    Matrix.transpose K * K + Matrix.transpose L * L = 1 ∧
      ∀ (ρ : PhyslibElectromagnetism.Laser.Microscopic.Op),
        PhyslibElectromagnetism.Laser.Microscopic.collision J r ρ =
          K * ρ * Matrix.transpose K + L * ρ * Matrix.transpose L
```

Hypotheses:

- `hJ : Matrix.transpose J * J * (Matrix.transpose J * J) = Matrix.transpose J * J`
- `hr : r ∈ Set.Icc 0 4`

### `PhyslibElectromagnetism.Laser.Microscopic.collision_expansion`

First-order jump and exact quadratic remainder per collision.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.collision_expansion
  (J ρ : PhyslibElectromagnetism.Laser.Microscopic.Op) (r : ℝ) :
  have P := Matrix.transpose J * J;
  PhyslibElectromagnetism.Laser.Microscopic.collision J r ρ =
    ρ + r • PhyslibElectromagnetism.Laser.jump J ρ +
      (r / 2) ^ 2 • (P * ρ * P - J * ρ * Matrix.transpose J)
```

### `PhyslibElectromagnetism.Laser.Microscopic.rotation`

Real rotation of the closed pair through angle bt.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.rotation (b t : ℝ) :
  PhyslibElectromagnetism.Laser.Microscopic.Op
```

Definition:

```lean
def rotation (b t : ℝ) : Op :=
  Real.cos (b*t) • (1 : Op) + Real.sin (b*t) • (!![0,-1;1,0] : Op)
```

### `PhyslibElectromagnetism.Laser.Microscopic.rotation_solves`

The first column is the rotating-wave trajectory starting from
the excited level. The second is the same solution rotated by π/2.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.rotation_solves (b t : ℝ) (j : Fin 2) :
  PhyslibElectromagnetism.Laser.Microscopic.Rotating b
    (fun s => ↑(PhyslibElectromagnetism.Laser.Microscopic.rotation b s 0 j))
    (fun s => ↑(PhyslibElectromagnetism.Laser.Microscopic.rotation b s 1 j)) t
```

### `PhyslibElectromagnetism.Laser.Microscopic.rotation_orthogonal`

Orthogonality of the resonant propagator.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.rotation_orthogonal (b t : ℝ) :
  Matrix.transpose (PhyslibElectromagnetism.Laser.Microscopic.rotation b t) *
      PhyslibElectromagnetism.Laser.Microscopic.rotation b t =
    1
```

### `PhyslibElectromagnetism.Laser.Microscopic.step`

One coherent step followed by three fresh environments for pump,
decay and pure dephasing. Use u,d,h ≥ 0, and times t ≥ 0 small enough
that ut, dt, ht/2 ≤ 4.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.step (b u d h : ℝ)
  (ρ : PhyslibElectromagnetism.Laser.Microscopic.Op) (t : ℝ) :
  PhyslibElectromagnetism.Laser.Microscopic.Op
```

Definition:

```lean
def step (b u d h : ℝ) (ρ : Op) (t : ℝ) : Op :=
  collision !![1,0;0,-1] (h/2*t)
    (collision !![0,0;1,0] (d*t)
      (collision !![0,1;0,0] (u*t) (rotation b t * ρ * (rotation b t).transpose)))
```

### `PhyslibElectromagnetism.Laser.Microscopic.step_generator`

The microscopic step starts at the identity and its derivative
is precisely the generator used by `Laser.bloch` at Ω = 2b. This is
a local statement. The three rates are independent bath inputs.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.step_generator (b u d h : ℝ)
  (ρ : PhyslibElectromagnetism.Laser.Microscopic.Op) :
  PhyslibElectromagnetism.Laser.Microscopic.step b u d h ρ 0 = ρ ∧
    HasDerivAt (PhyslibElectromagnetism.Laser.Microscopic.step b u d h ρ)
      (PhyslibElectromagnetism.Laser.generator (2 * b) u d h ρ) 0
```

### `PhyslibElectromagnetism.Laser.Microscopic.TwoState`

A channel realised by an isometry into a two-state environment
followed by discarding that environment.

```lean
def PhyslibElectromagnetism.Laser.Microscopic.TwoState
  (F :
    PhyslibElectromagnetism.Laser.Microscopic.Op → PhyslibElectromagnetism.Laser.Microscopic.Op) :
  Prop
```

Definition:

```lean
def TwoState (F : Op → Op) : Prop :=
  ∃ K L : Op, K.transpose * K + L.transpose * L = 1 ∧
    ∀ ρ, F ρ = K * ρ * K.transpose + L * ρ * L.transpose
```

### `PhyslibElectromagnetism.Laser.Microscopic.step_dilation`

For physical exposures (for example u = d = h = t = 1) the full
step uses one orthogonal rotation and three two-state environments.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.step_dilation (b : ℝ) {u d h t : ℝ}
  (hu : u * t ∈ Set.Icc 0 4) (hd : d * t ∈ Set.Icc 0 4) (hh : h / 2 * t ∈ Set.Icc 0 4) :
  ∃ R A B C,
    Matrix.transpose R * R = 1 ∧
      PhyslibElectromagnetism.Laser.Microscopic.TwoState A ∧
        PhyslibElectromagnetism.Laser.Microscopic.TwoState B ∧
          PhyslibElectromagnetism.Laser.Microscopic.TwoState C ∧
            ∀ (ρ : PhyslibElectromagnetism.Laser.Microscopic.Op),
              PhyslibElectromagnetism.Laser.Microscopic.step b u d h ρ t =
                C (B (A (R * ρ * Matrix.transpose R)))
```

Hypotheses:

- `hu : u * t ∈ Set.Icc 0 4`
- `hd : d * t ∈ Set.Icc 0 4`
- `hh : h / 2 * t ∈ Set.Icc 0 4`

### `PhyslibElectromagnetism.Laser.Microscopic.step_bloch`

Directly on a unit-trace state the coherent rotation and three
collisions recover the resonant Bloch rates. The calculation is valid even
outside the physical disk D²+P² ≤ 1 by linear extension.

```lean
theorem PhyslibElectromagnetism.Laser.Microscopic.step_bloch (b u d h D P : ℝ) :
  have dx := u - d - (u + d) * D - 2 * b * P;
  have dp := 2 * b * D - ((u + d) / 2 + h) * P;
  HasDerivAt
    (PhyslibElectromagnetism.Laser.Microscopic.step b u d h
      (PhyslibElectromagnetism.Laser.state D P))
    !![dx / 2, dp / 2; dp / 2, -dx / 2] 0
```
