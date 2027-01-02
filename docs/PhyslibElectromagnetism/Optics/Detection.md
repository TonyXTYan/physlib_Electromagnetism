# Single-mode photon detection and emission

Module `PhyslibElectromagnetism.Optics.Detection`, source [`PhyslibElectromagnetism/Optics/Detection.lean`](../../../PhyslibElectromagnetism/Optics/Detection.lean).

Work in the interaction picture at resonance, with rotating-wave Hamiltonian
`H/ħ = g(a†σ₋ + aσ₊)`, real coupling g in rad/s and time in seconds.
We assume the bosonic number-basis matrix elements and the Born rule.
A ground-state two-level probe registers a binary event. An ideal
number-resolving detector measures photon number over an entire gate.
These are distinct experiments.

The resonant block is adapted from QMKitChecks/Cavity.lean at
adba4ab1d2e9a4741fa63ff2a57715703d11b267 (MIT, copyright 2026 Tony Yan,
see LICENSE-QMKit). The independent amplitude filter follows
PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.lean at
c905fd1873f514270a8358690cbd97b1ae4a8771 (Apache 2.0).
Those projects have separate Lake roots. Here we also need uniqueness,
infinite photon-number sums and error control for a finite gate.

### `PhyslibElectromagnetism.Detection.Coupled`

Interaction-picture Schrödinger equation with total excitation N.
From ground and n photons take N = n. From excited and n photons take
N = n + 1. The first amplitude refers to the initial atomic level.
At N = 0 the unused second component stays zero if initially zero.

```lean
def PhyslibElectromagnetism.Detection.Coupled (g : ℝ) (N : ℕ) (x y : ℝ → ℂ) : Prop
```

Definition:

```lean
def Coupled (g : ℝ) (N : ℕ) (x y : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt x (-I * ↑(g * √(N : ℝ)) * y t) t ∧
    HasDerivAt y (-I * ↑(g * √(N : ℝ)) * x t) t
```

### `PhyslibElectromagnetism.Detection.stay`

Survival amplitude for a unit basis state.

```lean
def PhyslibElectromagnetism.Detection.stay (g : ℝ) (N : ℕ) (t : ℝ) : ℂ
```

Definition:

```lean
def stay (g : ℝ) (N : ℕ) (t : ℝ) : ℂ := Real.cos (g * √(N : ℝ) * t)
```

### `PhyslibElectromagnetism.Detection.exchange`

Amplitude for a simultaneous atomic transition and photon exchange.

```lean
def PhyslibElectromagnetism.Detection.exchange (g : ℝ) (N : ℕ) (t : ℝ) : ℂ
```

Definition:

```lean
def exchange (g : ℝ) (N : ℕ) (t : ℝ) : ℂ := -I * Real.sin (g * √(N : ℝ) * t)
```

### `PhyslibElectromagnetism.Detection.coupled_solution`

The resonant pair evolves under the microscopic coupling, including
the zero-coupling and vacuum cases.

```lean
theorem PhyslibElectromagnetism.Detection.coupled_solution (g : ℝ) (N : ℕ) :
  PhyslibElectromagnetism.Detection.Coupled g N (PhyslibElectromagnetism.Detection.stay g N)
      (PhyslibElectromagnetism.Detection.exchange g N) ∧
    PhyslibElectromagnetism.Detection.stay g N 0 = 1 ∧
      PhyslibElectromagnetism.Detection.exchange g N 0 = 0
```

### `PhyslibElectromagnetism.Detection.Coupled.born`

Every solution with initially unoccupied second state gives the
same transition probability. This also handles arbitrary initial
amplitudes in a superposition of photon numbers.

```lean
theorem PhyslibElectromagnetism.Detection.Coupled.born {g : ℝ} {N : ℕ} {x y : ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.Coupled g N x y) (hy : y 0 = 0) (t : ℝ) :
  Complex.normSq (y t) = Complex.normSq (x 0) * Real.sin (g * √↑N * t) ^ 2
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coupled g N x y`
- `hy : y 0 = 0`

### `PhyslibElectromagnetism.Detection.vacuum`

In vacuum an initially excited atom can emit into the mode, whereas
a ground-state probe never clicks. This is reversible single-mode
spontaneous emission, without any continuum or decay-rate hypothesis.

```lean
theorem PhyslibElectromagnetism.Detection.vacuum (g t : ℝ) :
  Complex.normSq (PhyslibElectromagnetism.Detection.exchange g 1 t) = Real.sin (g * t) ^ 2 ∧
    Complex.normSq (PhyslibElectromagnetism.Detection.exchange g 0 t) = 0
```

### `PhyslibElectromagnetism.Detection.annihilate`

Annihilation in the number basis, acting coefficient by coefficient.
Hilbert-space domain questions are separate from these identities.

```lean
def PhyslibElectromagnetism.Detection.annihilate (u : ℕ → ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
def annihilate (u : ℕ → ℂ) (n : ℕ) : ℂ := (√((n : ℝ) + 1) : ℝ) * u (n+1)
```

### `PhyslibElectromagnetism.Detection.create`

Creation has no vacuum component.

```lean
def PhyslibElectromagnetism.Detection.create (u : ℕ → ℂ) : ℕ → ℂ
```

Definition:

```lean
def create (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (√((n : ℝ) + 1) : ℝ) * u n
```

### `PhyslibElectromagnetism.Detection.ladder_commutator`

The same ladder coefficients as the coherent eigenstate give the
identity commutator. At n = 0 the second product vanishes.

```lean
theorem PhyslibElectromagnetism.Detection.ladder_commutator (u : ℕ → ℂ) (n : ℕ) :
  PhyslibElectromagnetism.Detection.annihilate (PhyslibElectromagnetism.Detection.create u) n -
      PhyslibElectromagnetism.Detection.create (PhyslibElectromagnetism.Detection.annihilate u) n =
    u n
```

### `PhyslibElectromagnetism.Detection.Coherent`

A normalised single-mode annihilation eigenstate with eigenvalue α.
The squared modulus of α has units of photons per gate.

```lean
structure PhyslibElectromagnetism.Detection.Coherent (a : ℕ → ℂ) (α : ℂ) : Prop
```

Definition:

```lean
structure Coherent (a : ℕ → ℂ) (α : ℂ) : Prop where
  normalised : HasSum (fun n => normSq (a n)) 1
  lower (n : ℕ) : annihilate a n = α * a n
```

### `PhyslibElectromagnetism.Detection.amplitudes`

Canonical coherent-state amplitudes, with the vacuum phase fixed.

```lean
def PhyslibElectromagnetism.Detection.amplitudes (α : ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
def amplitudes (α : ℂ) (n : ℕ) : ℂ :=
  (√(Real.exp (-normSq α) / n.factorial) : ℝ) * α ^ n
```

### `PhyslibElectromagnetism.Detection.amplitudes_born`

The Born weights are the Poisson masses, including α = 0.

```lean
theorem PhyslibElectromagnetism.Detection.amplitudes_born (α : ℂ) (n : ℕ) :
  Complex.normSq (PhyslibElectromagnetism.Detection.amplitudes α n) =
    Real.exp (-Complex.normSq α) * (Complex.normSq α ^ n / ↑n.factorial)
```

### `PhyslibElectromagnetism.Detection.coherent_amplitudes`

There is a normalised eigenstate for every complex field amplitude.

```lean
theorem PhyslibElectromagnetism.Detection.coherent_amplitudes (α : ℂ) :
  PhyslibElectromagnetism.Detection.Coherent (PhyslibElectromagnetism.Detection.amplitudes α) α
```

### `PhyslibElectromagnetism.Detection.Coherent.recurrence`

The lowering equation forces a recurrence for successive Born weights.

```lean
theorem PhyslibElectromagnetism.Detection.Coherent.recurrence {a : ℕ → ℂ} {α : ℂ}
  (h : PhyslibElectromagnetism.Detection.Coherent a α) (n : ℕ) :
  (↑n + 1) * Complex.normSq (a (n + 1)) = Complex.normSq α * Complex.normSq (a n)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coherent a α`

### `PhyslibElectromagnetism.Detection.Coherent.moments`

First and second raw moments exist and follow from the eigenstate
equation and normalisation alone, without an assumed counting distribution.

```lean
theorem PhyslibElectromagnetism.Detection.Coherent.moments {a : ℕ → ℂ} {α : ℂ}
  (h : PhyslibElectromagnetism.Detection.Coherent a α) :
  HasSum (fun n => ↑n * Complex.normSq (a n)) (Complex.normSq α) ∧
    HasSum (fun n => ↑n ^ 2 * Complex.normSq (a n)) (Complex.normSq α ^ 2 + Complex.normSq α)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coherent a α`

### `PhyslibElectromagnetism.Detection.Coherent.shot_noise`

Ideal number-resolving counts in one gate obey the optical square
law and have shot-noise variance equal to their mean.

```lean
theorem PhyslibElectromagnetism.Detection.Coherent.shot_noise {a : ℕ → ℂ} {α : ℂ}
  (h : PhyslibElectromagnetism.Detection.Coherent a α) :
  HasSum (fun n => ↑n * Complex.normSq (a n)) (Complex.normSq α) ∧
    HasSum (fun n => (↑n - Complex.normSq α) ^ 2 * Complex.normSq (a n)) (Complex.normSq α)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coherent a α`

### `PhyslibElectromagnetism.Detection.filtered`

Loss acts linearly on the coherent amplitude. For a port amplitude
u in √W, efficiency η and gate duration T, take scale = η T / (ħω).
Thus the squared amplitude is in detected photons per gate.

```lean
def PhyslibElectromagnetism.Detection.filtered (scale : ℝ) (u : ℂ) : ℂ
```

Definition:

```lean
def filtered (scale : ℝ) (u : ℂ) : ℂ := (√scale : ℝ) * u
```

### `PhyslibElectromagnetism.Detection.filtered_sq`

Amplitude attenuation scales the photon number by the power factor.

```lean
theorem PhyslibElectromagnetism.Detection.filtered_sq (u : ℂ) {scale : ℝ} (hs : 0 ≤ scale) :
  Complex.normSq (PhyslibElectromagnetism.Detection.filtered scale u) = scale * ‖u‖ ^ 2
```

Hypotheses:

- `hs : 0 ≤ scale`

### `PhyslibElectromagnetism.Detection.port_counts`

In a single coherent mode the sum port of a balanced combiner has
mean and variance equal to its interference fringe in detected photons.
Apply also with phase shifted by π for the other port.

```lean
theorem PhyslibElectromagnetism.Detection.port_counts {a : ℕ → ℂ} (u v k : ℂ) («δ» scale : ℝ)
  (hk : ‖k‖ ^ 2 = 1 / 2) (hs : 0 ≤ scale)
  (h :
    PhyslibElectromagnetism.Detection.Coherent a
      (PhyslibElectromagnetism.Detection.filtered scale
        (k • (u + Complex.exp (↑«δ» * Complex.I) • v)))) :
  have mean :=
    scale *
      PhyslibElectromagnetism.Interference.port ‖u‖ ‖v‖
        (PhyslibElectromagnetism.Interference.contrast u v) («δ» + (inner ℂ u v).arg);
  HasSum (fun n => ↑n * Complex.normSq (a n)) mean ∧
    HasSum (fun n => (↑n - mean) ^ 2 * Complex.normSq (a n)) mean
```

Hypotheses:

- `hk : ‖k‖ ^ 2 = 1 / 2`
- `hs : 0 ≤ scale`
- `h : PhyslibElectromagnetism.Detection.Coherent a (PhyslibElectromagnetism.Detection.filtered scale (k • (u + Complex.exp (↑«δ» * Complex.I) • v)))`

### `PhyslibElectromagnetism.Detection.Coupled.weak_error`

Finite-time error of replacing a two-level probe by a weak probe.
In a basis state the leading probability is (gt)²n for absorption and
(gt)²(n + 1) for emission. The excess one is the vacuum contribution.

```lean
theorem PhyslibElectromagnetism.Detection.Coupled.weak_error {g : ℝ} {N : ℕ} {x y : ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.Coupled g N x y) (hy : y 0 = 0) (t : ℝ) :
  0 ≤ (g * t) ^ 2 * ↑N * Complex.normSq (x 0) - Complex.normSq (y t) ∧
    (g * t) ^ 2 * ↑N * Complex.normSq (x 0) - Complex.normSq (y t) ≤
      (g * t) ^ 4 / 3 * ↑N ^ 2 * Complex.normSq (x 0)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coupled g N x y`
- `hy : y 0 = 0`

### `PhyslibElectromagnetism.Detection.Probe`

Atomic probe with arbitrary incident photon amplitudes. Use d = 0
for a ground-state absorber and d = 1 for an excited emitter.

```lean
structure PhyslibElectromagnetism.Detection.Probe (a : ℕ → ℂ) (g : ℝ) (d : ℕ) : Type
```

Definition:

```lean
structure Probe (a : ℕ → ℂ) (g : ℝ) (d : ℕ) where
  initial : ℕ → ℝ → ℂ
  changed : ℕ → ℝ → ℂ
  coupled (n : ℕ) : Coupled g (n+d) (initial n) (changed n)
  starts (n : ℕ) : initial n 0 = a n
  empty (n : ℕ) : changed n 0 = 0
```

### `PhyslibElectromagnetism.Detection.evolve`

A probe exists for all inputs, including vacuum and nonzero coupling.

```lean
def PhyslibElectromagnetism.Detection.evolve (a : ℕ → ℂ) (g : ℝ) (d : ℕ) :
  PhyslibElectromagnetism.Detection.Probe a g d
```

Definition:

```lean
def evolve (a : ℕ → ℂ) (g : ℝ) (d : ℕ) : Probe a g d where
  initial n t := a n * stay g (n+d) t
  changed n t := a n * exchange g (n+d) t
  coupled n t := by
    obtain ⟨u,v⟩ := (coupled_solution g (n+d)).1 t
    exact ⟨(u.const_mul _).congr_deriv (by ring), (v.const_mul _).congr_deriv (by ring)⟩
  starts n := by simp [stay]
  empty n := by simp [exchange]
```

### `PhyslibElectromagnetism.Detection.Probe.probability`

Born probability summed over orthogonal outgoing photon numbers.

```lean
def PhyslibElectromagnetism.Detection.Probe.probability {g : ℝ} {a : ℕ → ℂ} {d : ℕ}
  (p : PhyslibElectromagnetism.Detection.Probe a g d) (t : ℝ) : ℝ
```

Definition:

```lean
def Probe.probability (p : Probe a g d) (t : ℝ) : ℝ :=
  ∑' n, normSq (p.changed n t)
```

### `PhyslibElectromagnetism.Detection.Probe.error`

For coherent input the transition sum converges and has a certified
fourth-order remainder, uniformly over all photon numbers. The leading
coefficient changes from the mean to the mean plus one on excitation.

```lean
theorem PhyslibElectromagnetism.Detection.Probe.error {g : ℝ} {a : ℕ → ℂ} {α : ℂ} {d : ℕ}
  (p : PhyslibElectromagnetism.Detection.Probe a g d)
  (h : PhyslibElectromagnetism.Detection.Coherent a α) (t : ℝ) :
  (Summable fun n => Complex.normSq (p.changed n t)) ∧
    0 ≤ (g * t) ^ 2 * (Complex.normSq α + ↑d) - p.probability t ∧
      (g * t) ^ 2 * (Complex.normSq α + ↑d) - p.probability t ≤
        (g * t) ^ 4 / 3 * ((Complex.normSq α + ↑d) ^ 2 + Complex.normSq α)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coherent a α`

### `PhyslibElectromagnetism.Detection.Probe.short_time`

The actual short-time transition coefficient. Absorption gives the
square law and the difference for emission is g² even at zero input.
The limit is through nonzero gate durations.

```lean
theorem PhyslibElectromagnetism.Detection.Probe.short_time {g : ℝ} {a : ℕ → ℂ} {α : ℂ} {d : ℕ}
  (p : PhyslibElectromagnetism.Detection.Probe a g d)
  (h : PhyslibElectromagnetism.Detection.Coherent a α) :
  Filter.Tendsto (fun t => p.probability t / t ^ 2) (nhdsWithin 0 {0}ᶜ)
    (nhds (g ^ 2 * (Complex.normSq α + ↑d)))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.Coherent a α`

### `PhyslibElectromagnetism.Detection.Probe.bounds`

The change probability lies in [0,1] for every normalised input,
including non-coherent fields and arbitrary interaction times.

```lean
theorem PhyslibElectromagnetism.Detection.Probe.bounds {g : ℝ} {a : ℕ → ℂ} {d : ℕ}
  (p : PhyslibElectromagnetism.Detection.Probe a g d) (h : HasSum (fun n => Complex.normSq (a n)) 1)
  (t : ℝ) : 0 ≤ p.probability t ∧ p.probability t ≤ 1
```

Hypotheses:

- `h : HasSum (fun n => Complex.normSq (a n)) 1`

### `PhyslibElectromagnetism.Detection.JaynesCummings`

Componentwise Schrödinger evolution for the full single-mode resonant
Jaynes–Cummings interaction in the number basis. Here e and b are the
excited and ground amplitudes respectively. Neither a photon cutoff nor
a single occupied excitation sector is assumed.

```lean
def PhyslibElectromagnetism.Detection.JaynesCummings (g : ℝ) (e b : ℕ → ℝ → ℂ) : Prop
```

Definition:

```lean
def JaynesCummings (g : ℝ) (e b : ℕ → ℝ → ℂ) : Prop :=
  ∀ n t, HasDerivAt (e n) (-I * g * annihilate (fun i => b i t) n) t ∧
         HasDerivAt (b n) (-I * g * create (fun i => e i t) n) t
```

### `PhyslibElectromagnetism.Detection.jaynesCummings_iff`

The ladder Hamiltonian splits exactly into the dark vacuum and
independent doublets. The coefficient √(n+1) enters both directions.

```lean
theorem PhyslibElectromagnetism.Detection.jaynesCummings_iff {g : ℝ} {e b : ℕ → ℝ → ℂ} :
  PhyslibElectromagnetism.Detection.JaynesCummings g e b ↔
    (∀ (t : ℝ), HasDerivAt (b 0) 0 t) ∧
      ∀ (n : ℕ), PhyslibElectromagnetism.Detection.Coupled g (n + 1) (e n) (b (n + 1))
```

### `PhyslibElectromagnetism.Detection.jaynesCummings_solutions`

For each incident field the full equations admit both atomic
preparations used in the detection and emission limits.

```lean
theorem PhyslibElectromagnetism.Detection.jaynesCummings_solutions (a : ℕ → ℂ) (g : ℝ) :
  (∃ e b,
      PhyslibElectromagnetism.Detection.JaynesCummings g e b ∧
        (∀ (n : ℕ), e n 0 = 0) ∧ ∀ (n : ℕ), b n 0 = a n) ∧
    ∃ e b,
      PhyslibElectromagnetism.Detection.JaynesCummings g e b ∧
        (∀ (n : ℕ), e n 0 = a n) ∧ ∀ (n : ℕ), b n 0 = 0
```

### `PhyslibElectromagnetism.Detection.JaynesCummings.emitter`

Restrict a solution with an initially excited atom to its emission
sectors. There is no initial population in the ground level.

```lean
def PhyslibElectromagnetism.Detection.JaynesCummings.emitter {g : ℝ} {a : ℕ → ℂ} {e b : ℕ → ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.JaynesCummings g e b) (he : ∀ (n : ℕ), e n 0 = a n)
  (hb : ∀ (n : ℕ), b n 0 = 0) : PhyslibElectromagnetism.Detection.Probe a g 1
```

Definition:

```lean
def JaynesCummings.emitter (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = a n) (hb : ∀ n, b n 0 = 0) : Probe a g 1 where
  initial := e
  changed n := b (n+1)
  coupled := (jaynesCummings_iff.mp h).2
  starts := he
  empty n := hb (n+1)
```

### `PhyslibElectromagnetism.Detection.JaynesCummings.absorber`

Restrict a solution with an initially ground-state atom to its
absorption sectors. A vacuum input cannot excite the atom.

```lean
def PhyslibElectromagnetism.Detection.JaynesCummings.absorber {g : ℝ} {a : ℕ → ℂ} {e b : ℕ → ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.JaynesCummings g e b) (he : ∀ (n : ℕ), e n 0 = 0)
  (hb : ∀ (n : ℕ), b n 0 = a n) : PhyslibElectromagnetism.Detection.Probe a g 0
```

Definition:

```lean
def JaynesCummings.absorber (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = 0) (hb : ∀ n, b n 0 = a n) : Probe a g 0 where
  initial := b
  changed
    | 0 => fun _ => 0
    | n+1 => e n
  coupled n t := by
    cases n with
    | zero =>
      constructor
      · simpa using (jaynesCummings_iff.mp h).1 t
      · simpa using (hasDerivAt_const t (0 : ℂ))
    | succ n =>
      obtain ⟨u,v⟩ := (jaynesCummings_iff.mp h).2 n t
      exact ⟨v,u⟩
  starts := hb
  empty n := by cases n <;> simp [he]
```

### `PhyslibElectromagnetism.Detection.JaynesCummings.port_limit`

Starting with a ground-state atom at the sum port, the total excited
population divided by time squared tends to the classical interference
fringe times g² and the photon conversion factor. This derives the
weak-probe square law directly from the coupled amplitudes.

```lean
theorem PhyslibElectromagnetism.Detection.JaynesCummings.port_limit {g : ℝ} {a : ℕ → ℂ} {e b : ℕ → ℝ → ℂ}
  (h : PhyslibElectromagnetism.Detection.JaynesCummings g e b) (he : ∀ (n : ℕ), e n 0 = 0)
  (hb : ∀ (n : ℕ), b n 0 = a n) (u v k : ℂ) («δ» scale : ℝ) (hk : ‖k‖ ^ 2 = 1 / 2) (hs : 0 ≤ scale)
  (ha :
    PhyslibElectromagnetism.Detection.Coherent a
      (PhyslibElectromagnetism.Detection.filtered scale
        (k • (u + Complex.exp (↑«δ» * Complex.I) • v)))) :
  Filter.Tendsto (fun t => (∑' (n : ℕ), Complex.normSq (e n t)) / t ^ 2) (nhdsWithin 0 {0}ᶜ)
    (nhds
      (g ^ 2 *
        (scale *
          PhyslibElectromagnetism.Interference.port ‖u‖ ‖v‖
            (PhyslibElectromagnetism.Interference.contrast u v) («δ» + (inner ℂ u v).arg))))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.JaynesCummings g e b`
- `he : ∀ (n : ℕ), e n 0 = 0`
- `hb : ∀ (n : ℕ), b n 0 = a n`
- `hk : ‖k‖ ^ 2 = 1 / 2`
- `hs : 0 ≤ scale`
- `ha : PhyslibElectromagnetism.Detection.Coherent a (PhyslibElectromagnetism.Detection.filtered scale (k • (u + Complex.exp (↑«δ» * Complex.I) • v)))`

### `PhyslibElectromagnetism.Detection.JaynesCummings.emission_limit`

An initially excited atom emits with a short-time coefficient
g²(‖α‖² + 1). The coefficient remains g² for a vacuum input.

```lean
theorem PhyslibElectromagnetism.Detection.JaynesCummings.emission_limit {g : ℝ} {a : ℕ → ℂ} {α : ℂ}
  {e b : ℕ → ℝ → ℂ} (h : PhyslibElectromagnetism.Detection.JaynesCummings g e b)
  (he : ∀ (n : ℕ), e n 0 = a n) (hb : ∀ (n : ℕ), b n 0 = 0)
  (ha : PhyslibElectromagnetism.Detection.Coherent a α) :
  Filter.Tendsto (fun t => (∑' (n : ℕ), Complex.normSq (b n t)) / t ^ 2) (nhdsWithin 0 {0}ᶜ)
    (nhds (g ^ 2 * (Complex.normSq α + 1)))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Detection.JaynesCummings g e b`
- `he : ∀ (n : ℕ), e n 0 = a n`
- `hb : ∀ (n : ℕ), b n 0 = 0`
- `ha : PhyslibElectromagnetism.Detection.Coherent a α`
