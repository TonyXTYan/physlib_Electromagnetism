# Scattering powers from interior Maxwell data

Module `PhyslibElectromagnetism.Curved.WaveLimits`, source [`PhyslibElectromagnetism/Curved/WaveLimits.lean`](../../../PhyslibElectromagnetism/Curved/WaveLimits.lean).

For any axial degree on the Schwarzschild exterior and real ω > 0,
the free-wave energy of each real radial solution has an integrating
factor that makes it decrease outwards. This gives finite incoming and
outgoing power limits at infinity without imposing them. The Wronskian
transports their difference to the horizon.

The boundary condition of zero outward power at the horizon remains
an input. No radial solution or normalisation is postulated at infinity.
The theorem is conditional on a pair of interior solutions. Quadratures
are combined as m.R + i n.R, with time convention exp(−iωt).

### `PhyslibElectromagnetism.Curved.Multipole.energy`

Free-wave energy of one real radial profile, using tortoise momentum.
The centrifugal contribution is excluded.

```lean
def PhyslibElectromagnetism.Curved.Multipole.energy (m : PhyslibElectromagnetism.Curved.Scattering.Mode)
  (M ω r : ℝ) : ℝ
```

Definition:

```lean
def energy (m : Mode) (M ω r : ℝ) : ℝ :=
  (ω * m.R r)^2 + (m.momentum (schwarzschild M) r)^2
```

### `PhyslibElectromagnetism.Curved.Multipole.energy_deriv`

The derivative is integrable at infinity once the energy is bounded.
There is no singular lapse factor in this coordinate-radius derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.energy_deriv {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω r : ℝ} (hM : 0 < M)
  (h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) (hr : 2 * M < r) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Multipole.energy m M ω)
    (2 * PhyslibElectromagnetism.Curved.Angular.eigen l / r ^ 2 * m.R r *
      m.momentum (GeneralRelativity.Metrics.Spherical.schwarzschild M) r)
    r
```

Hypotheses:

- `hM : 0 < M`
- `h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Multipole.envelope`

A monotone radial envelope, finite on each compact exterior interval.

```lean
def PhyslibElectromagnetism.Curved.Multipole.envelope (l : ℕ)
  (m : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω r : ℝ) : ℝ
```

Definition:

```lean
def envelope (l : ℕ) (m : Mode) (M ω r : ℝ) : ℝ :=
  energy m M ω r * Real.exp ((eigen l / ω) / r)
```

### `PhyslibElectromagnetism.Curved.Multipole.envelope_antitone`

The outgoing integrating factor removes a nonnegative square.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.envelope_antitone {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ} (hM : 0 < M) (hw : 0 < ω)
  (h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) :
  AntitoneOn (PhyslibElectromagnetism.Curved.Multipole.envelope l m M ω) (Set.Ioi (2 * M))
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`

### `PhyslibElectromagnetism.Curved.Multipole.energy_limit`

Finite limiting energy at infinity for every exterior real solution.
No amplitude limit is required for the oscillatory profile itself.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.energy_limit {l : ℕ}
  {m : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ} (hM : 0 < M) (hw : 0 < ω)
  (h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω) :
  ∃ q, Filter.Tendsto (PhyslibElectromagnetism.Curved.Multipole.energy m M ω) Filter.atTop (nhds q)
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `h : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`

### `PhyslibElectromagnetism.Curved.Multipole.power_sum`

Outward and inward powers add to the two free energies with a
common positive normalisation.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.power_sum
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (M ω r : ℝ) :
  m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1 r +
      m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1) r =
    (PhyslibElectromagnetism.Curved.Multipole.energy m M ω r +
        PhyslibElectromagnetism.Curved.Multipole.energy n M ω r) /
      (2 * ω ^ 2)
```

### `PhyslibElectromagnetism.Curved.Multipole.infinity`

Existence of the power limits at infinity from the radial system.
The power difference is constant throughout the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.infinity {l : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ} (hM : 0 < M) (hw : 0 < ω)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω) :
  ∃ I R,
    Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1))
        Filter.atTop (nhds I) ∧
      Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1)
          Filter.atTop (nhds R) ∧
        ∀ (r : ℝ),
          2 * M < r →
            m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1 r -
                m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1) r =
              R - I
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`

### `PhyslibElectromagnetism.Curved.Multipole.from_maxwell`

No incident, reflected or transmitted amplitude limit needs to be
supplied. Given non-node Maxwell samples and vanishing outward power at
the horizon, the incident and reflected powers I and R exist at infinity.
The horizon absorbs I − R, strictly positive for a nontrivial profile.

```lean
theorem PhyslibElectromagnetism.Curved.Multipole.from_maxwell {l : ℕ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {M ω : ℝ} (hM : 0 < M) (hw : 0 < ω)
  (hm : PhyslibElectromagnetism.Curved.Multipole.samples l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.samples l n M ω)
  (ho :
    Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)) :
  ∃ I R,
    Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1))
        Filter.atTop (nhds I) ∧
      Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1)
          Filter.atTop (nhds R) ∧
        Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω (-1))
            (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds (I - R)) ∧
          0 ≤ R ∧
            R ≤ I ∧
              ∀ (r : ℝ),
                2 * M < r →
                  0 <
                      PhyslibElectromagnetism.Curved.Multipole.energy m M ω r +
                        PhyslibElectromagnetism.Curved.Multipole.energy n M ω r →
                    R < I
```

Hypotheses:

- `hM : 0 < M`
- `hw : 0 < ω`
- `hm : PhyslibElectromagnetism.Curved.Multipole.samples l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.samples l n M ω`
- `ho : Filter.Tendsto (m.power n (GeneralRelativity.Metrics.Spherical.schwarzschild M) ω 1) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
