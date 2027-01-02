# Scattering states and uniqueness for two incident electromagnetic waves

Module `PhyslibElectromagnetism.Curved.ScatteringState`, source [`PhyslibElectromagnetism/Curved/ScatteringState.lean`](../../../PhyslibElectromagnetism/Curved/ScatteringState.lean).

Use positive real frequency, the exp(−iωt) convention and geometrised
units. A labels the incident wave from infinity, B the incident wave
from the past horizon, T the wave entering the future horizon and R
the wave returning to infinity. The boundary conditions specify
complex phases as well as powers. The mode time functions are not part
of radial uniqueness.

### `PhyslibElectromagnetism.Curved.Interaction.ports`

Complex boundary amplitudes supplied through the two real rotating
quadratures.

```lean
def PhyslibElectromagnetism.Curved.Interaction.ports
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω : ℝ) (F : Filter ℝ) (I O : ℂ) : Prop
```

Definition:

```lean
def ports (m n : Mode) (M ω : ℝ) (F : Filter ℝ) (I O : ℂ) : Prop :=
  traceAt m M ω F (realData I O) ∧ traceAt n M ω F (imagData I O)
```

### `PhyslibElectromagnetism.Curved.Interaction.State`

A pair of real radial solutions with both incident amplitudes and
both output amplitudes specified.

```lean
structure PhyslibElectromagnetism.Curved.Interaction.State (l : ℕ) (M ω : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (A B T R : ℂ) : Prop
```

Definition:

```lean
structure State (l : ℕ) (M ω : ℝ) (m n : Mode) (A B T R : ℂ) : Prop where
  /-- Real radial equation. -/
  re : solution l m M ω
  /-- Imaginary radial equation. -/
  im : solution l n M ω
  /-- The negative-phase wave goes into the horizon. -/
  horizon : ports m n M ω (𝓝[>] (2*M)) T B
  /-- The positive-phase wave escapes towards infinity. -/
  infinity : ports m n M ω atTop A R
```

### `PhyslibElectromagnetism.Curved.Interaction.ports_iff`

Simultaneous inbound and outbound coefficients are equivalent to
the pair of real traces.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.ports_iff {M ω : ℝ} {A B : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {F : Filter ℝ} {x y : ℝ × ℝ} [F.NeBot]
  (a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω F x)
  (b : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω F y) :
  PhyslibElectromagnetism.Curved.Interaction.ports m n M ω F A B ↔
    A = PhyslibElectromagnetism.Curved.Interaction.inward x y ∧
      B = PhyslibElectromagnetism.Curved.Interaction.outward x y
```

Hypotheses:

- `[F.NeBot]`
- `a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω F x`
- `b : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω F y`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.ports_iff_outputs`

The two incident waves determine the two outputs, for every
solution of the radial equations.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.ports_iff_outputs {l : ℕ} {M ω : ℝ} {A B T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω)
  (h :
    PhyslibElectromagnetism.Curved.Interaction.ports m n M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
      T B) :
  PhyslibElectromagnetism.Curved.Interaction.ports m n M ω Filter.atTop A R ↔
    T = P.toHorizon A B ∧ R = P.toInfinity A B
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `h : PhyslibElectromagnetism.Curved.Interaction.ports m n M ω (nhdsWithin (2 * M) (Set.Ioi (2 * M))) T B`

### `PhyslibElectromagnetism.Curved.Interaction.Frame.construct`

Construct both real quadratures, with harmonic time factors
cos(ωt) and sin(ωt), for arbitrary incident waves.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.Frame.construct {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) (hw : 0 < ω) (A B : ℂ) :
  ∃ p q,
    PhyslibElectromagnetism.Curved.Interaction.State l M ω
      (PhyslibElectromagnetism.Curved.Interaction.mode M ω 0 p)
      (PhyslibElectromagnetism.Curved.Interaction.mode M ω (-Real.pi / 2) q) A B (P.toHorizon A B)
      (P.toInfinity A B)
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.state_exists`

Existence of a radial scattering state with arbitrary incoming
complex amplitudes and exact power conservation.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.state_exists {M ω : ℝ} (l : ℕ) (hM : 0 < M) (hw : 0 < ω)
  (A B : ℂ) :
  ∃ m n T R,
    PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R ∧
      Complex.normSq T + Complex.normSq R = Complex.normSq A + Complex.normSq B
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.State.unique`

Equality of the incident waves forces equality of the output
amplitudes and of both radial profiles throughout the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.unique {l : ℕ} {M ω : ℝ} {A B T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R) (hM : 0 < M) (hw : 0 < ω)
  {u v : PhyslibElectromagnetism.Curved.Scattering.Mode} {T' R' : ℂ}
  (g : PhyslibElectromagnetism.Curved.Interaction.State l M ω u v A B T' R') :
  T = T' ∧ R = R' ∧ Set.EqOn m.R u.R (Set.Ioi (2 * M)) ∧ Set.EqOn n.R v.R (Set.Ioi (2 * M))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R`
- `hM : 0 < M`
- `hw : 0 < ω`
- `g : PhyslibElectromagnetism.Curved.Interaction.State l M ω u v A B T' R'`

### `PhyslibElectromagnetism.Curved.Interaction.state_of_solution`

Every pair of real C² radial solutions admits a unique scattering
interpretation. No boundary expansion need be assumed.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.state_of_solution {l : ℕ} {M ω : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} (hM : 0 < M) (hw : 0 < ω)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) :
  ∃ A B T R, PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`

### `PhyslibElectromagnetism.Curved.Interaction.State.no_outgoing`

At positive real frequency there is no nonzero solution with purely
outgoing boundary data at both ends.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.no_outgoing {l : ℕ} {M ω : ℝ} {T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 0 0 T R) (hM : 0 < M)
  (hw : 0 < ω) : T = 0 ∧ R = 0 ∧ ∀ (r : ℝ), 2 * M < r → m.R r = 0 ∧ n.R r = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 0 0 T R`
- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.local_power`

At every radius the existing power convention is the squared
modulus of the appropriate complex wave coefficient.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.local_power {ω : ℝ}
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (M : ℝ) (hw : 0 < ω) (r : ℝ) :
  m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1) r =
      Complex.normSq
        (PhyslibElectromagnetism.Curved.Interaction.inward
          (PhyslibElectromagnetism.Curved.Interaction.data m M ω r)
          (PhyslibElectromagnetism.Curved.Interaction.data n M ω r)) ∧
    m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1 r =
      Complex.normSq
        (PhyslibElectromagnetism.Curved.Interaction.outward
          (PhyslibElectromagnetism.Curved.Interaction.data m M ω r)
          (PhyslibElectromagnetism.Curved.Interaction.data n M ω r))
```

Hypotheses:

- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.ports.powers`

Amplitude data give the corresponding power limits, with either
boundary filter.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.ports.powers {M ω : ℝ} {A B : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {F : Filter ℝ}
  (h : PhyslibElectromagnetism.Curved.Interaction.ports m n M ω F A B) (hw : 0 < ω) :
  Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1)) F
      (nhds (Complex.normSq A)) ∧
    Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1) F
      (nhds (Complex.normSq B))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.ports m n M ω F A B`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.ingoing`

A unit incident wave from infinity gives nonzero transmission
through the horizon, strictly subunit reflection, and no outgoing
horizon power. The limiting values are proved from the solution.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.ingoing {M ω : ℝ} (l : ℕ) (hM : 0 < M) (hw : 0 < ω) :
  ∃ m n T R,
    PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R ∧
      0 < Complex.normSq T ∧
        Complex.normSq R < 1 ∧
          Complex.normSq T + Complex.normSq R = 1 ∧
            Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1))
                Filter.atTop (nhds 1) ∧
              Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1)
                  Filter.atTop (nhds (Complex.normSq R)) ∧
                Filter.Tendsto
                    (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1))
                    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds (Complex.normSq T)) ∧
                  Filter.Tendsto
                    (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1)
                    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
