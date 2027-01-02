# Unitary scattering for continuous frequency spectra

Module `PhyslibElectromagnetism.Curved.FrequencySpace`, source [`PhyslibElectromagnetism/Curved/FrequencySpace.lean`](../../../PhyslibElectromagnetism/Curved/FrequencySpace.lean).

Take the L² space of the two asymptotic amplitudes as a function of
positive real frequency. Use Lebesgue measure for ordinary frequency
packets, or any measure encoding a common weight in both ports. The
continuous dependence proved in FrequencyMatrix is essential for
descent to almost-everywhere equivalence classes.

### `PhyslibElectromagnetism.Curved.SphericalWave.dω`

Lebesgue measure dω on the open positive frequency axis.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.dω :
  MeasureTheory.Measure { x // x ∈ PhyslibElectromagnetism.Curved.SphericalWave.Frequency }
```

Definition:

```lean
abbrev dω := Measure.comap (Subtype.val : Frequency → ℝ) volume
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Spectrum`

Two-ended finite-power spectra for the chosen frequency measure.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.Spectrum
  (μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  AddSubgroup
    (↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency →ₘ[μ]
      PhyslibElectromagnetism.Curved.SphericalWave.Ports)
```

Definition:

```lean
abbrev Spectrum (μ : Measure Frequency) := Lp Ports 2 μ
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily`

Bundle of isometric port maps continuous in frequency and data,
in both directions.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily : Type
```

Definition:

```lean
structure MatrixFamily where
  matrix : Frequency → Ports ≃ₗᵢ[ℂ] Ports
  forward : Continuous (fun p : Frequency × Ports => matrix p.1 p.2)
  backward : Continuous (fun p : Frequency × Ports => (matrix p.1).symm p.2)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.inverse`

Reverse the input and output ports pointwise.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.inverse
  (P : PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily) :
  PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily
```

Definition:

```lean
def inverse : MatrixFamily :=
  ⟨fun w => (P.matrix w).symm, P.backward, P.forward⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.mem`

Pointwise scattering preserves square integrability.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.mem
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency}
  (P : PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  MeasureTheory.MemLp (fun w => (P.matrix w) (↑↑a w)) 2 μ
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.act`

Pointwise multiplication, as an element of the same L² space.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.act
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency}
  (P : PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)
```

Definition:

```lean
def act (a : Spectrum μ) : Spectrum μ := (P.mem a).toLp _
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.formula`

The fibre formula holds almost everywhere.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.formula
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency}
  (P : PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ,
    ↑↑(P.act a) w = (P.matrix w) (↑↑a w)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.operator`

The direct integral of the isometric port maps, with explicit
inverse. This proves surjectivity on the entire spectrum space.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily.operator
  (P : PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily)
  (μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ) ≃ₗᵢ[ℂ]
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)
```

Definition:

```lean
def operator (μ : Measure Frequency) : Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ where
  toFun := P.act
  invFun := P.inverse.act
  left_inv a := by
    apply Lp.ext
    filter_upwards [P.inverse.formula (P.act a),P.formula a] with w hw ha
    rw [hw,ha]
    exact (P.matrix w).symm_apply_apply _
  right_inv a := by
    apply Lp.ext
    filter_upwards [P.formula (P.inverse.act a),P.inverse.formula a] with w hw ha
    rw [hw,ha]
    exact (P.matrix w).apply_symm_apply _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [P.formula (a+b),P.formula a,P.formula b,Lp.coeFn_add a b,
      Lp.coeFn_add (P.act a) (P.act b)] with w hw ha hb hi ho
    simp only [hw,hi,ho,Pi.add_apply,map_add,ha,hb]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [P.formula (c • a),P.formula a,Lp.coeFn_smul c a,Lp.coeFn_smul c (P.act a)]
      with w hw ha hi ho
    change P.act (c • a) w = (c • P.act a) w
    simp only [hw,hi,ho,Pi.smul_apply,map_smul,ha]
  norm_map' a := by
    change ‖P.act a‖ = ‖a‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
    filter_upwards [P.formula a] with w hw
    rw [hw,LinearIsometryEquiv.norm_map]
```

### `PhyslibElectromagnetism.Curved.SphericalWave.physicalFamily`

The Schwarzschild family, obtained from the compact radial flow.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.physicalFamily {M : ℝ} (l : ℕ) (hM : 0 < M) :
  PhyslibElectromagnetism.Curved.SphericalWave.MatrixFamily
```

Definition:

```lean
def physicalFamily : MatrixFamily :=
  ⟨fibre l hM,fibre_continuous l hM,inverse_continuous l hM⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering`

Continuous-frequency Schwarzschild scattering at fixed degree.
Both parities and every azimuthal order use the same radial transfer.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering {M : ℝ} (l : ℕ) (hM : 0 < M)
  (μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ) ≃ₗᵢ[ℂ]
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)
```

Definition:

```lean
def spectralScattering (μ : Measure Frequency) : Spectrum μ ≃ₗᵢ[ℂ] Spectrum μ :=
  (physicalFamily l hM).operator μ
```

### `PhyslibElectromagnetism.Curved.SphericalWave.spectral_formula`

The unitary operator has the unique radial input-output law
almost everywhere in frequency.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.spectral_formula
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} {M : ℝ}
  (l : ℕ) (hM : 0 < M) (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ,
    ↑↑((PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM μ) a) w =
      (PhyslibElectromagnetism.Curved.SphericalWave.fibre l hM w) (↑↑a w)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.spectral_interference`

Preservation of complex interference over the entire frequency
axis in ordinary Lebesgue spectral power.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.spectral_interference {M : ℝ} (l : ℕ) (hM : 0 < M)
  (a b :
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum
        PhyslibElectromagnetism.Curved.SphericalWave.dω)) :
  inner ℂ
      ((PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM
          PhyslibElectromagnetism.Curved.SphericalWave.dω)
        a)
      ((PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM
          PhyslibElectromagnetism.Curved.SphericalWave.dω)
        b) =
    inner ℂ a b
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.spectral_iff`

Identification of the unitary law by actual scattering traces
of arbitrary radial solutions.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.spectral_iff
  {μ : MeasureTheory.Measure ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency} {M : ℝ}
  (l : ℕ) (hM : 0 < M) (a b : ↥(PhyslibElectromagnetism.Curved.SphericalWave.Spectrum μ)) :
  b = (PhyslibElectromagnetism.Curved.SphericalWave.spectralScattering l hM μ) a ↔
    ∀ᵐ (w : ↑PhyslibElectromagnetism.Curved.SphericalWave.Frequency) ∂μ,
      ∃ m n,
        PhyslibElectromagnetism.Curved.SphericalWave.Harmonic l M (↑w) m n ((↑↑a w).ofLp 0)
          ((↑↑a w).ofLp 1) ((↑↑b w).ofLp 1) ((↑↑b w).ofLp 0)
```

Hypotheses:

- `hM : 0 < M`
