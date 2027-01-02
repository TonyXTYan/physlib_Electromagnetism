# Schwarzschild scattering as a Maxwell boundary-value problem

Module `PhyslibElectromagnetism.Curved.SchwarzschildWaves`, source [`PhyslibElectromagnetism/Curved/SchwarzschildWaves.lean`](../../../PhyslibElectromagnetism/Curved/SchwarzschildWaves.lean).

Take G = c = 1 and time factor exp(−iωt). The two-port state constructed
by radial evolution gives a real Maxwell potential on the regular open
exterior. In the one-sided problem the signed current is strictly
negative and a quantitative energy estimate bounds the transmitted
power below. No boundary data are imposed on a coordinate singularity.

### `PhyslibElectromagnetism.Curved.Interaction.State.conservation`

Every solution with the specified two-sided data conserves power.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.conservation {l : ℕ} {M ω : ℝ} {A B T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R) (hM : 0 < M)
  (hw : 0 < ω) : Complex.normSq T + Complex.normSq R = Complex.normSq A + Complex.normSq B
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R`
- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.State.transmission_bound`

The radial energy envelope gives a frequency-dependent lower bound
on transmitted power for a wave incident only from infinity.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.transmission_bound {l : ℕ} {M ω : ℝ} {T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R) (hM : 0 < M)
  (hw : 0 < ω) :
  2 / (1 + Real.exp (PhyslibElectromagnetism.Curved.Angular.eigen l / ω / (2 * M))) ≤
    Complex.normSq T
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R`
- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.State.inward_current`

Strictly inward current for a unit incident wave. In particular,
both quadratures cannot vanish simultaneously at any finite radius.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.inward_current {l : ℕ} {M ω : ℝ} {T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R) (hM : 0 < M) (hw : 0 < ω)
  {r : ℝ} (hr : 2 * M < r) :
  m.current n (GeneralRelativity.Metrics.Spherical.schwarzschild M) r < 0 ∧ (m.R r ≠ 0 ∨ n.R r ≠ 0)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R`
- `hM : 0 < M`
- `hw : 0 < ω`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Interaction.maxwell_scattering`

Two-sided Maxwell scattering. The permitted input data are arbitrary
complex amplitudes at the two ends. The solution satisfies the full
real vacuum equations everywhere on the regular exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.maxwell_scattering {M ω : ℝ} (l : ℕ) (hM : 0 < M)
  (hw : 0 < ω) (A B : ℂ) :
  ∃ m n T R,
    PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R ∧
      (∀ (t : ℝ), m.T t = Real.cos (ω * t) ∧ n.T t = Real.sin (ω * t)) ∧
        ∀ (x : SpaceTime),
          2 * M < GeneralRelativity.Metrics.Spherical.radius x →
            0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
              PhyslibElectromagnetism.Curved.closed
                  (PhyslibElectromagnetism.Curved.field
                    (PhyslibElectromagnetism.Curved.Interaction.superpose l m n))
                  x ∧
                ∀ (j : PhyslibElectromagnetism.Curved.Idx),
                  PhyslibElectromagnetism.Curved.divergence
                      (PhyslibElectromagnetism.Curved.flux
                        PhyslibElectromagnetism.Curved.Radial.weight
                        (GeneralRelativity.Metrics.Spherical.ginvComp
                          (GeneralRelativity.Metrics.Spherical.schwarzschild M))
                        (PhyslibElectromagnetism.Curved.field
                          (PhyslibElectromagnetism.Curved.Interaction.superpose l m n)))
                      x j =
                    0
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`

### `PhyslibElectromagnetism.Curved.Interaction.unique_at_infinity`

Prescribing the two rotating coefficients at spatial infinity also
determines a real radial solution uniquely, without a condition at the
horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.unique_at_infinity {l : ℕ} {M ω : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} (hM : 0 < M) (hw : 0 < ω)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) {x : ℝ × ℝ}
  (a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω Filter.atTop x)
  (b : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω Filter.atTop x) :
  Set.EqOn m.R n.R (Set.Ioi (2 * M))
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `a : PhyslibElectromagnetism.Curved.Interaction.traceAt m M ω Filter.atTop x`
- `b : PhyslibElectromagnetism.Curved.Interaction.traceAt n M ω Filter.atTop x`

### `PhyslibElectromagnetism.Curved.Interaction.State.amplitudes_unique`

The four complex amplitudes are intrinsic to the pair of real
radial profiles, including their phases.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.amplitudes_unique {l : ℕ} {M ω : ℝ} {A B T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R) {A' B' T' R' : ℂ}
  (g : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A' B' T' R') :
  A = A' ∧ B = B' ∧ T = T' ∧ R = R'
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A B T R`
- `g : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n A' B' T' R'`

### `PhyslibElectromagnetism.Curved.Interaction.State.nonzero_field`

For every physical multipole and every exterior radius the unit
incident state has a nonzero electric field component somewhere on
the sphere during a cycle. This excludes a pure gauge solution.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.State.nonzero_field {l : ℕ} {M ω : ℝ} {T R : ℂ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode}
  (h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R) (hl : 0 < l) (hM : 0 < M)
  (hw : 0 < ω) (ht : ∀ (t : ℝ), m.T t = Real.cos (ω * t) ∧ n.T t = Real.sin (ω * t)) {r : ℝ}
  (hr : 2 * M < r) :
  ∃ x,
    GeneralRelativity.Metrics.Spherical.radius x = r ∧
      0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) ∧
        PhyslibElectromagnetism.Curved.field
            (PhyslibElectromagnetism.Curved.Interaction.superpose l m n) x (Sum.inl 0) (Sum.inr 2) ≠
          0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Interaction.State l M ω m n 1 0 T R`
- `hl : 0 < l`
- `hM : 0 < M`
- `hw : 0 < ω`
- `ht : ∀ (t : ℝ), m.T t = Real.cos (ω * t) ∧ n.T t = Real.sin (ω * t)`
- `hr : 2 * M < r`
