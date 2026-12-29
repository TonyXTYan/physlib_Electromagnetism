# Unitary Maxwell scattering on the sum of angular channels

Module `PhyslibElectromagnetism.Curved.ChannelSpace`, source [`PhyslibElectromagnetism/Curved/ChannelSpace.lean`](../../../PhyslibElectromagnetism/Curved/ChannelSpace.lean).

Use the ordering (infinity, horizon) at both ends. The amplitudes are
normalised by the radial Wronskian. Each channel consists of one real
angular harmonic and one parity. One may fix the frequency or list
discrete frequencies. This is a Hilbert space result for the radial
scattering data. Pointwise convergence of a series of fields is a
separate issue.

### `PhyslibElectromagnetism.Curved.SphericalWave.Ports`

Two complex amplitudes in the order (infinity, horizon).

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.Ports : Type
```

Definition:

```lean
abbrev Ports := EuclideanSpace ℂ (Fin 2)
```

### `PhyslibElectromagnetism.Curved.SphericalWave.outgoing`

Reflected and transmitted amplitudes of a two-ended incident wave.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.outgoing {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def outgoing (P : Frame l M ω) (v : Ports) : Ports :=
  WithLp.toLp 2 ![P.toInfinity (v 0) (v 1), P.toHorizon (v 0) (v 1)]
```

### `PhyslibElectromagnetism.Curved.SphericalWave.reverse`

Complex conjugation reverses the time convention in each port.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.reverse
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def reverse (v : Ports) : Ports := WithLp.toLp 2 (fun i => conj (v i))
```

### `PhyslibElectromagnetism.Curved.SphericalWave.time_reversal`

Interchanging the incident and output states with conjugation gives
a second physical solution. This also proves surjectivity.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.time_reversal {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  PhyslibElectromagnetism.Curved.SphericalWave.outgoing P
      (PhyslibElectromagnetism.Curved.SphericalWave.reverse
        (PhyslibElectromagnetism.Curved.SphericalWave.outgoing P v)) =
    PhyslibElectromagnetism.Curved.SphericalWave.reverse v
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.block`

Per-channel complex-linear isometric isomorphism with an explicit
inverse supplied by time reversal.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.block {l : ℕ} {M ω : ℝ}
  (P : PhyslibElectromagnetism.Curved.Interaction.Frame l M ω) (hM : 0 < M) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports ≃ₗᵢ[ℂ]
    PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def block (P : Frame l M ω) (hM : 0 < M) : Ports ≃ₗᵢ[ℂ] Ports where
  toFun := outgoing P
  invFun v := reverse (outgoing P (reverse v))
  left_inv v := by
    change reverse (outgoing P (reverse (outgoing P v))) = v
    rw [time_reversal P hM, reverse_reverse]
  right_inv v := by
    change outgoing P (reverse (outgoing P (reverse v))) = v
    rw [time_reversal P hM, reverse_reverse]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [outgoing, Frame.toInfinity, Frame.toHorizon] <;> ring
  map_smul' c v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [outgoing, Frame.toInfinity, Frame.toHorizon] <;> ring
  norm_map' v := by
    change ‖outgoing P v‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    apply congrArg Real.sqrt
    have e := P.unitarity hM (v 0) (v 1)
    rw [add_comm] at e
    simp only [Complex.normSq_eq_norm_sq] at e
    exact e
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel`

Physical channels of the real angular basis. Positive and negative
azimuthal Fourier modes are paired into cosine and sine.

```lean
structure PhyslibElectromagnetism.Curved.SphericalWave.Channel : Type
```

Definition:

```lean
structure Channel where
  degree : ℕ
  order : ℕ
  sine : Bool
  electric : Bool
  frequency : ℝ
  degree_pos : 0 < degree
  allowed : order ≤ degree
  phase_ok : sine = true → 0 < order
  positive : 0 < frequency
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.phase`

Angular phase for the real sine or cosine harmonic.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.Channel.phase
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) : ℝ
```

Definition:

```lean
def Channel.phase (c : Channel) : ℝ := if c.sine then -Real.pi / 2 else 0
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.admissible`

The selected order and phase are nondegenerate.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.admissible
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (h : c.order = 0) :
  Real.cos c.phase ≠ 0
```

Hypotheses:

- `h : c.order = 0`

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.field`

Field from one channel with the selected magnetic or electric parity.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.Channel.field
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (M : ℝ)
  (m n : PhyslibElectromagnetism.Curved.Scattering.Mode) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def Channel.field (c : Channel) (M : ℝ) (m n : Mode) :=
  if c.electric then electricWave M c.degree c.order c.phase m n
  else wave c.degree c.order c.phase m n
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.operator`

Scattering operator of a physical channel, constructed from the
radial solutions. Its action is independent of the choice of frame by
the two-sided uniqueness theorem.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.Channel.operator {M : ℝ}
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M) :
  PhyslibElectromagnetism.Curved.SphericalWave.Ports ≃ₗᵢ[ℂ]
    PhyslibElectromagnetism.Curved.SphericalWave.Ports
```

Definition:

```lean
def Channel.operator (c : Channel) (hM : 0 < M) : Ports ≃ₗᵢ[ℂ] Ports :=
  block (Classical.choice (frame_exists c.degree hM c.positive)) hM
```

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.traces`

The operator agrees with the traces of every scattering solution.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.traces {M : ℝ}
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  {v : PhyslibElectromagnetism.Curved.SphericalWave.Ports}
  {m n : PhyslibElectromagnetism.Curved.Scattering.Mode} {T R : ℂ}
  (h :
    PhyslibElectromagnetism.Curved.Interaction.State c.degree M c.frequency m n (v.ofLp 0)
      (v.ofLp 1) T R) :
  ((c.operator hM) v).ofLp 0 = R ∧ ((c.operator hM) v).ofLp 1 = T
```

Hypotheses:

- `hM : 0 < M`
- `h : PhyslibElectromagnetism.Curved.Interaction.State c.degree M c.frequency m n (v.ofLp 0) (v.ofLp 1) T R`

### `PhyslibElectromagnetism.Curved.SphericalWave.Channel.realise`

Realise any incoming pair by an actual two-form in the prescribed
channel, with both boundary traces and both vacuum laws.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.Channel.realise {M : ℝ}
  (c : PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (v : PhyslibElectromagnetism.Curved.SphericalWave.Ports) :
  ∃ m n,
    PhyslibElectromagnetism.Curved.SphericalWave.Harmonic c.degree M c.frequency m n (v.ofLp 0)
        (v.ofLp 1) (((c.operator hM) v).ofLp 1) (((c.operator hM) v).ofLp 0) ∧
      ∀ (x : SpaceTime),
        2 * M < GeneralRelativity.Metrics.Spherical.radius x →
          0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
            PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
              (GeneralRelativity.Metrics.Spherical.schwarzschild M) (c.field M m n) x
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace`

The radial power space of a discrete angular and frequency family.

```lean
abbrev PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace.{u_1} (ι : Type u_1) :
  AddSubgroup (PreLp fun x => PhyslibElectromagnetism.Curved.SphericalWave.Ports)
```

Definition:

```lean
abbrev PowerSpace (ι : Type*) := lp (fun _ : ι => Ports) 2
```

### `PhyslibElectromagnetism.Curved.SphericalWave.lift`

Apply a family of isometries to square-summable data.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.lift.{u_1} {ι : Type u_1}
  (U :
    ι →
      PhyslibElectromagnetism.Curved.SphericalWave.Ports ≃ₗᵢ[ℂ]
        PhyslibElectromagnetism.Curved.SphericalWave.Ports)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι)) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι)
```

Definition:

```lean
def lift (U : ι → Ports ≃ₗᵢ[ℂ] Ports) (a : PowerSpace ι) : PowerSpace ι :=
  ⟨fun i => U i (a i), Memℓp.of_norm (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp a).norm)⟩
```

### `PhyslibElectromagnetism.Curved.SphericalWave.scattering`

Unitary direct sum over all listed channels, including an infinite
family. Each input is square summable with no finite-support condition.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.scattering.{u_1} {M : ℝ} {ι : Type u_1}
  (c : ι → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M) :
  ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι) ≃ₗᵢ[ℂ]
    ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι)
```

Definition:

```lean
def scattering (c : ι → Channel) (hM : 0 < M) : PowerSpace ι ≃ₗᵢ[ℂ] PowerSpace ι where
  toFun := lift fun i => (c i).operator hM
  invFun := lift fun i => ((c i).operator hM).symm
  left_inv a := by
    apply lp.ext
    exact funext fun i => ((c i).operator hM).symm_apply_apply (a i)
  right_inv a := by
    apply lp.ext
    exact funext fun i => ((c i).operator hM).apply_symm_apply (a i)
  map_add' a b := by
    apply lp.ext
    exact funext fun i => map_add ((c i).operator hM) (a i) (b i)
  map_smul' z a := by
    apply lp.ext
    exact funext fun i => map_smul ((c i).operator hM) z (a i)
  norm_map' a := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) a]
    simp [lift]
```

### `PhyslibElectromagnetism.Curved.SphericalWave.interference`

The scattering isometry preserves the full complex pairing, hence
relative-phase interference as well as total power.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.interference.{u_1} {M : ℝ} {ι : Type u_1}
  (c : ι → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (a b : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι)) :
  inner ℂ ((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a)
      ((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) b) =
    inner ℂ a b
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.SphericalWave.realise_all`

The direct-sum operator simultaneously realises all channels of
the input data through radial solutions and vacuum Maxwell fields.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.realise_all.{u_1} {M : ℝ} {ι : Type u_1}
  (c : ι → PhyslibElectromagnetism.Curved.SphericalWave.Channel) (hM : 0 < M)
  (a : ↥(PhyslibElectromagnetism.Curved.SphericalWave.PowerSpace ι)) :
  ∃ m n,
    ∀ (i : ι),
      PhyslibElectromagnetism.Curved.SphericalWave.Harmonic (c i).degree M (c i).frequency (m i)
          (n i) ((↑a i).ofLp 0) ((↑a i).ofLp 1)
          ((↑((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a) i).ofLp 1)
          ((↑((PhyslibElectromagnetism.Curved.SphericalWave.scattering c hM) a) i).ofLp 0) ∧
        ∀ (x : SpaceTime),
          2 * M < GeneralRelativity.Metrics.Spherical.radius x →
            0 < Real.sin (GeneralRelativity.Metrics.Spherical.polar x) →
              PhyslibElectromagnetism.Curved.SphericalWave.Vacuum
                (GeneralRelativity.Metrics.Spherical.schwarzschild M) ((c i).field M (m i) (n i)) x
```

Hypotheses:

- `hM : 0 < M`
