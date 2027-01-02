# A convergent angular mode sum for the static self-force

Module `PhyslibElectromagnetism.Curved.CopsonModes`, source [`PhyslibElectromagnetism/Curved/CopsonModes.lean`](../../../PhyslibElectromagnetism/Curved/CopsonModes.lean).

Project the measured radial force on the source sphere onto Legendre
modes, using the measure s ds in chordal distance. Each coefficient is
finite. The leading angular pole contributes the same number to every
degree. We subtract that number inside the sum and prove convergence
of ordinary, degree-ordered partial sums to the Smith–Will value for
a neutral black hole. The proof uses no summability prescription.

### `PhyslibElectromagnetism.Curved.Copson.forceMode`

The actual Legendre coefficient at the pole, before subtraction.
The integration variable is angular chordal distance.

```lean
def PhyslibElectromagnetism.Curved.Copson.forceMode (M b q c : ℝ) (l : ℕ) : ℝ
```

Definition:

```lean
def forceMode (M b q c : ℝ) (l : ℕ) :=
  Chord.mode (fun s => s * transverse M b q c s) l
```

### `PhyslibElectromagnetism.Curved.Copson.regular_chord`

The observed force times the angular Jacobian has a continuous
extension. After the pole is removed the force itself extends as a
C² function of chordal distance.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.regular_chord {M b : ℝ} (q c : ℝ) (hM : 0 < M)
  (hb : 2 * M < b) :
  ∃ F,
    ContDiff ℝ 2 F ∧
      F 0 = q ^ 2 * c / b ^ 3 ∧
        ∀ s ∈ Set.Ioo 0 2,
          s * PhyslibElectromagnetism.Curved.Copson.transverse M b q c s =
            PhyslibElectromagnetism.Curved.Copson.pole M b q + s * F s
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.mode_integrable`

Absolute integrability of every force mode before subtraction.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.mode_integrable {M b : ℝ} (q c : ℝ) (hM : 0 < M)
  (hb : 2 * M < b) (l : ℕ) :
  IntervalIntegrable
    (fun s =>
      PhyslibElectromagnetism.Curved.Chord.P l s *
        (s * PhyslibElectromagnetism.Curved.Copson.transverse M b q c s))
    MeasureTheory.volume 0 2
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.mode_limit`

Subtraction of the local pole from each mode gives the static
finite part. The sum starts with ℓ = 0 and includes every degree.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.mode_limit {M b : ℝ} (q c : ℝ) (hM : 0 < M) (hb : 2 * M < b) :
  Filter.Tendsto
    (fun l =>
      ∑ n ∈ Finset.range (l + 1),
        (PhyslibElectromagnetism.Curved.Copson.forceMode M b q c n -
          PhyslibElectromagnetism.Curved.Copson.pole M b q))
    Filter.atTop (nhds (q ^ 2 * c / b ^ 3))
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.smith_will_modes`

On a neutral hole the degree-ordered sum and the symmetric radial
point-splitting prescription yield the same outward force.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.smith_will_modes {M b q c r : ℝ} (hM : 0 < M) (hb : 2 * M < b)
  (hq : q ≠ 0) (hr : 2 * M < r) (hs : r < b)
  (hc : PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = 0) :
  Filter.Tendsto
      (fun l =>
        ∑ n ∈ Finset.range (l + 1),
          (PhyslibElectromagnetism.Curved.Copson.forceMode M b q c n -
            PhyslibElectromagnetism.Curved.Copson.pole M b q))
      Filter.atTop (nhds (q ^ 2 * M / b ^ 3)) ∧
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.average M b q c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q ^ 2 * M / b ^ 3))
```

Hypotheses:

- `hM : 0 < M`
- `hb : 2 * M < b`
- `hq : q ≠ 0`
- `hr : 2 * M < r`
- `hs : r < b`
- `hc : PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = 0`
