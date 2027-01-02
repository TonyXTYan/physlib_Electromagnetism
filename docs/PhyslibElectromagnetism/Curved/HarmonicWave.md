# Real harmonic electromagnetic fields on the Schwarzschild exterior

Module `PhyslibElectromagnetism.Curved.HarmonicWave`, source [`PhyslibElectromagnetism/Curved/HarmonicWave.lean`](../../../PhyslibElectromagnetism/Curved/HarmonicWave.lean).

The sum of the two quadrature potentials represents the real part of
a wave with time factor exp(−iωt). We verify both Maxwell equations on
the whole regular exterior with sin θ > 0, including nodal points.
The chart order is (t,r,θ,φ) with signature (−,+,+,+) and G = c = 1.

### `PhyslibElectromagnetism.Curved.Interaction.superpose`

A real field potential obtained by adding two separated modes.

```lean
def PhyslibElectromagnetism.Curved.Interaction.superpose (l : ℕ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def superpose (l : ℕ) (m n : Mode) (x : SpaceTime 3) (i : Idx) :=
  potential l m x i + potential l n x i
```

### `PhyslibElectromagnetism.Curved.Interaction.harmonic`

Harmonic oscillator equation for the time factor of the constructed
mode, with arbitrary time phase.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.harmonic (M ω «δ» : ℝ) (q : ℝ → ℝ × ℝ) (t : ℝ) :
  deriv (deriv (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q).T) t =
    -ω ^ 2 * (PhyslibElectromagnetism.Curved.Interaction.mode M ω «δ» q).T t
```

### `PhyslibElectromagnetism.Curved.Interaction.maxwell`

Both source-free Maxwell equations for a sum of harmonic quadratures,
without a restriction to non-nodes or to either asymptotic region.

```lean
theorem PhyslibElectromagnetism.Curved.Interaction.maxwell {l : ℕ} {M ω : ℝ}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {x : SpaceTime} (hM : 0 < M)
  (hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω)
  (hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω)
  (tm : ∀ (t : ℝ), deriv (deriv m.T) t = -ω ^ 2 * m.T t)
  (tn : ∀ (t : ℝ), deriv (deriv n.T) t = -ω ^ 2 * n.T t)
  (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (ha : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.Interaction.superpose l m n))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux PhyslibElectromagnetism.Curved.Radial.weight
            (GeneralRelativity.Metrics.Spherical.ginvComp
              (GeneralRelativity.Metrics.Spherical.schwarzschild M))
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Interaction.superpose l m n)))
          x j =
        0
```

Hypotheses:

- `hM : 0 < M`
- `hm : PhyslibElectromagnetism.Curved.Multipole.solution l m M ω`
- `hn : PhyslibElectromagnetism.Curved.Multipole.solution l n M ω`
- `tm : ∀ (t : ℝ), deriv (deriv m.T) t = -ω ^ 2 * m.T t`
- `tn : ∀ (t : ℝ), deriv (deriv n.T) t = -ω ^ 2 * n.T t`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `ha : 0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x)`
