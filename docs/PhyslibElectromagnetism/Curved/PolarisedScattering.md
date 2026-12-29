# Two-sided scattering of both Maxwell parities for any azimuthal order

Module `PhyslibElectromagnetism.Curved.PolarisedScattering`, source [`PhyslibElectromagnetism/Curved/PolarisedScattering.lean`](../../../PhyslibElectromagnetism/Curved/PolarisedScattering.lean).

The radial state in SchwarzschildWaves is shared by all orders and both
parities at fixed ℓ and ω. Here its real quadratures are tied to cosine
and sine for the exp(−iωt) convention. A and B are incident at infinity
and at the past horizon. T and R propagate into the future horizon and
back towards infinity. Work with real frequencies, M > 0 and G = c = 1.

### `PhyslibElectromagnetism.Curved.SphericalWave.Harmonic`

Two-sided scattering data with fixed time normalisation. The state
includes both C² exterior radial solutions and both complex end traces.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.Harmonic (l : ℕ) (M ω : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (A B T R : ℂ) : Prop
```

Definition:

```lean
structure Harmonic (l : ℕ) (M ω : ℝ) (m n : Mode) (A B T R : ℂ) : Prop where
  state : State l M ω m n A B T R
  cosine : ∀ t, m.T t = Real.cos (ω*t)
  sine : ∀ t, n.T t = Real.sin (ω*t)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.wave`

Real magnetic-parity field including both radial quadratures.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.wave (l k : ℕ) («δ» : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def wave (l k : ℕ) (δ : ℝ) (m n : Mode) :=
  field (potential l k δ m) + field (potential l k δ n)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.electricWave`

Real electric-parity field with the same incident data.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.electricWave (M : ℝ) (l k : ℕ) («δ» : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def electricWave (M : ℝ) (l k : ℕ) (δ : ℝ) (m n : Mode) :=
  star (schwarzschild M) (wave l k δ m n)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.harmonic_exists`

Every pair of prescribed incident amplitudes is realised.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.harmonic_exists {M ω : ℝ} (l : ℕ) (hM : 0 < M)
  (hw : 0 < ω) (A B : ℂ) :
  ∃ m n T R, PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.fields`

All azimuthal phases and both parities satisfy the source-free
Maxwell equations on the regular exterior.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.fields {M ω : ℝ} {l : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B T R : ℂ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R) (hM : 0 < M) (k : ℕ)
  («δ» : ℝ) (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
      (GeneralRelativity.Metrics.Spherical.schwarzschild M)
      (PhyslibElectromagnetism.Curved.SphericalWave.wave l k «δ» m n) x ∧
    PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
      (GeneralRelativity.Metrics.Spherical.schwarzschild M)
      (PhyslibElectromagnetism.Curved.SphericalWave.electricWave M l k «δ» m n) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R`
- `hM : 0 < M`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`

### `PhyslibElectromagnetism.Curved.SphericalWave.polarised_scattering`

Arbitrary, independently specified amplitudes of both parities.
For each set of incidences the resulting output amplitudes are unique
and total power is conserved.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.polarised_scattering {M ω : ℝ} (l k : ℕ) (hM : 0 < M)
  (hw : 0 < ω) («δ» η : ℝ) (A B C D : ℂ) :
  ∃ m n p q T R U V,
    PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R ∧
      PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω p q C D U V ∧
        (∀ (m' n' p' q' : PhyslibElectromagnetism.Curved.Scattering.Mode) (T' R' U' V' : ℂ),
            PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m' n' A B T' R' →
              PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω p' q' C D U' V' →
                T = T' ∧ R = R' ∧ U = U' ∧ V = V') ∧
          Complex.normSq T + Complex.normSq R + (Complex.normSq U + Complex.normSq V) =
              Complex.normSq A + Complex.normSq B + (Complex.normSq C + Complex.normSq D) ∧
            ∀ (x : SpaceTime),
              2 * M < GeneralRelativity.Metrics.Spherical.radius x →
                0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
                  PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                    (GeneralRelativity.Metrics.Spherical.schwarzschild M)
                    (PhyslibElectromagnetism.Curved.SphericalWave.wave l k «δ» m n +
                      PhyslibElectromagnetism.Curved.SphericalWave.electricWave M l k η p q)
                    x
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.axisymmetric`

Identity with the previously constructed axisymmetric field.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.axisymmetric {M ω : ℝ} {l : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {A B T R : ℂ} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R)
  (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.SphericalWave.wave l 0 0 m n x =
    PhyslibElectromagnetism.Curved.field
      (PhyslibElectromagnetism.Curved.Interaction.superpose l m n) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n A B T R`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hs : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`

### `PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.independent`

For unit incidence each physical order has a nonzero radial
magnetic field and a nonzero radial electric partner somewhere on every
exterior sphere. Hence neither parity is pure gauge, and the two
pointwise tensors there are linearly independent. The only excluded
phase is the identically zero azimuthal factor at k = 0.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Harmonic.independent {M ω : ℝ} {l k : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {T R : ℂ}
  (h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n 1 0 T R) (hM : 0 < M)
  (hw : 0 < ω) (hl : 0 < l) (hk : k ≤ l) {«δ» : ℝ} (hd : k = 0 → Real.cos «δ» ≠ 0) {r : ℝ}
  (hr : 2 * M < r) :
  ∃ x,
    GeneralRelativity.Metrics.Spherical.radius x = r ∧
      0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ∧
        PhyslibElectromagnetism.Curved.SphericalWave.wave l k «δ» m n x (Sum.inr 1) (Sum.inr 2) ≠
            0 ∧
          PhyslibElectromagnetism.Curved.SphericalWave.electricWave M l k «δ» m n x (Sum.inl 0)
                (Sum.inr 0) ≠
              0 ∧
            ∀ (a b : ℝ),
              a • PhyslibElectromagnetism.Curved.SphericalWave.wave l k «δ» m n x +
                    b • PhyslibElectromagnetism.Curved.SphericalWave.electricWave M l k «δ» m n x =
                  0 →
                a = 0 ∧ b = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M ω m n 1 0 T R`
- `hM : 0 < M`
- `hw : 0 < ω`
- `hl : 0 < l`
- `hk : k ≤ l`
- `hd : k = 0 → Real.cos «δ» ≠ 0`
- `hr : 2 * M < r`
