# Infinite Schwarzschild Maxwell packets

Module `PhyslibElectromagnetism.Curved.InfiniteWaves`, source [`PhyslibElectromagnetism/Curved/InfiniteWaves.lean`](../../../PhyslibElectromagnetism/Curved/InfiniteWaves.lean).

For every countable list of physical channels construct incident
amplitudes from infinity, positive in every channel. Their scattering
traces lie in the radial power space. The sum of the actual two-forms
converges throughout the regular exterior, solves both vacuum laws
and is nonzero somewhere on a prescribed exterior sphere.

### `PhyslibElectromagnetism.Curved.SphericalWave.modes`

Family of two-forms associated to a sequence of quadrature pairs.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.modes
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (M : ℝ)
  (m n : ℕ → PhyslibElectromagnetism.Curved.Scattering.Mode) (i : ℕ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def modes (c : ℕ → Channel) (M : ℝ) (m n : ℕ → Mode) (i : ℕ) :=
  (c i).field M (m i) (n i)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Packet`

Each term has genuine scattering traces in its channel. The
series itself is locally normally convergent and solves both Maxwell
equations at every event of the chart.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.Packet {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ))
  (m n : ℕ → PhyslibElectromagnetism.Curved.Scattering.Mode) : Prop
```

Definition:

```lean
structure Packet (c : ℕ → Channel) (hM : 0 < M) (a : PowerSpace ℕ) (m n : ℕ → Mode) : Prop where
  traces : ∀ i, Harmonic (c i).degree M (c i).frequency (m i) (n i)
    (a i 0) (a i 1) (scattering c hM a i 1) (scattering c hM a i 0)
  normal : LocallyNormal (exteriorChart M) (modes c M m n)
  vacuum : ∀ x ∈ exteriorChart M, Vacuum (schwarzschild M) (series (modes c M m n)) x
```

### `PhyslibElectromagnetism.Curved.SphericalWave.scaled_packet`

Realise the same rescaling at the level of incident data, radial
solutions, asymptotic traces and the summed Maxwell field.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.scaled_packet {M : ℝ}
  {m n : ℕ → PhyslibElectromagnetism.Curved.Scattering.Mode}
  {c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel} {hM : 0 < M}
  (v : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Ports)
  (h :
    ∀ (i : ℕ),
      PhyslibElectromagnetism.Curved.SphericalWave.Harmonic (c i).degree M (c i).frequency (m i)
          (n i) ((v i).ofLp 0) ((v i).ofLp 1) ((((c i).operator hM) (v i)).ofLp 1)
          ((((c i).operator hM) (v i)).ofLp 0) ∧
        ∀ (x : SpaceTime),
          2 * M < GeneralRelativity.Metrics.Spherical.radius x →
            0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
              PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                (GeneralRelativity.Metrics.Spherical.schwarzschild M) ((c i).field M (m i) (n i)) x)
  (w : ℕ → ℝ)
  (hn :
    PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal
      (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) fun i =>
      w i • PhyslibElectromagnetism.Curved.SphericalWave.modes c M m n i)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ℕ))
  (ha : ∀ (i : ℕ), ↑a i = w i • v i) :
  ∃ p q,
    PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM a p q ∧
      PhyslibElectromagnetism.Curved.SphericalWave.modes c M p q = fun i =>
        w i • PhyslibElectromagnetism.Curved.SphericalWave.modes c M m n i
```

Hypotheses:

- `hM : 0 < M`
- `h : ∀ (i : ℕ), PhyslibElectromagnetism.Curved.SphericalWave.Harmonic (c i).degree M (c i).frequency (m i) (n i) ((v i).ofLp 0) ((v i).ofLp 1) ((((c i).operator hM) (v i)).ofLp 1) ((((c i).operator hM) (v i)).ofLp 0) ∧ ∀ (x : SpaceTime), 2 * M < GeneralRelativity.Metrics.Spherical.radius x → 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) → PhyslibElectromagnetism.Curved.SphericalWave.Vacuum (GeneralRelativity.Metrics.Spherical.schwarzschild M) ((c i).field M (m i) (n i)) x`
- `hn : PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal (PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M) fun i => w i • PhyslibElectromagnetism.Curved.SphericalWave.modes c M m n i`
- `ha : ∀ (i : ℕ), ↑a i = w i • v i`

### `PhyslibElectromagnetism.Curved.SphericalWave.infinite_packet`

Genuine infinite packets for arbitrary lists of channels. All
incident amplitudes at infinity are strictly positive, all incident
amplitudes at the past horizon vanish, and there is a nonzero field
component somewhere on the chosen sphere.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.infinite_packet {M : ℝ}
  (c : ℕ → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M) {r : ℝ}
  (hr : 2 * M < r) :
  ∃ a p q,
    PhyslibElectromagnetism.Curved.SphericalWave.Packet c hM a p q ∧
      (∀ (i : ℕ), ∃ b, 0 < b ∧ (↑a i).ofLp 0 = ↑b ∧ (↑a i).ofLp 1 = 0) ∧
        ∃ x ∈ PhyslibElectromagnetism.Curved.SphericalWave.exteriorChart M,
          GeneralRelativity.Metrics.Spherical.radius x = r ∧
            ∃ i j,
              PhyslibElectromagnetism.Curved.SphericalWave.series
                  (PhyslibElectromagnetism.Curved.SphericalWave.modes c M p q) x i j ≠
                0
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`
