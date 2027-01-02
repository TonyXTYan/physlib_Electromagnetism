/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.PolarisedScattering
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Unitary Maxwell scattering on the sum of angular channels

Use the ordering (infinity, horizon) at both ends. The amplitudes are
normalised by the radial Wronskian. Each channel consists of one real
angular harmonic and one parity. One may fix the frequency or list
discrete frequencies. This is a Hilbert space result for the radial
scattering data. Pointwise convergence of a series of fields is a
separate issue.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Scattering Interaction
open scoped ComplexConjugate

/-- Two complex amplitudes in the order (infinity, horizon). -/
abbrev Ports := EuclideanSpace ℂ (Fin 2)

variable {l : ℕ} {M ω : ℝ}

/-- Reflected and transmitted amplitudes of a two-ended incident wave. -/
def outgoing (P : Frame l M ω) (v : Ports) : Ports :=
  WithLp.toLp 2 ![P.toInfinity (v 0) (v 1), P.toHorizon (v 0) (v 1)]

/-- Complex conjugation reverses the time convention in each port. -/
def reverse (v : Ports) : Ports := WithLp.toLp 2 (fun i => conj (v i))

private theorem reverse_reverse (v : Ports) : reverse (reverse v) = v := by
  apply PiLp.ext
  intro i
  exact starRingEnd_self_apply (v i)

/-- Interchanging the incident and output states with conjugation gives
a second physical solution. This also proves surjectivity. -/
theorem time_reversal (P : Frame l M ω) (hM : 0 < M) (v : Ports) :
    outgoing P (reverse (outgoing P v)) = reverse v := by
  let A := v 0
  let B := v 1
  let T := P.toHorizon A B
  let R := P.toInfinity A B
  have d := (P.solve hM A B T R).mpr ⟨rfl,rfl⟩
  have e : conj B = P.toHorizon (conj R) (conj T) ∧
      conj A = P.toInfinity (conj R) (conj T) := by
    apply (P.solve hM _ _ _ _).mp
    constructor
    · simpa [add_comm] using congrArg (starRingEnd ℂ) d.2
    · simpa [add_comm] using congrArg (starRingEnd ℂ) d.1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact e.2.symm
  · exact e.1.symm

/-- Per-channel complex-linear isometric isomorphism with an explicit
inverse supplied by time reversal. -/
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

/-- Physical channels of the real angular basis. Positive and negative
azimuthal Fourier modes are paired into cosine and sine. -/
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

/-- Angular phase for the real sine or cosine harmonic. -/
def Channel.phase (c : Channel) : ℝ := if c.sine then -Real.pi / 2 else 0

/-- The selected order and phase are nondegenerate. -/
theorem Channel.admissible (c : Channel) (h : c.order = 0) : Real.cos c.phase ≠ 0 := by
  have hn : c.sine ≠ true := fun hs => (c.phase_ok hs).ne' h
  simp [phase, hn]

/-- Field from one channel with the selected magnetic or electric parity. -/
def Channel.field (c : Channel) (M : ℝ) (m n : Mode) :=
  if c.electric then electricWave M c.degree c.order c.phase m n
  else wave c.degree c.order c.phase m n

/-- Scattering operator of a physical channel, constructed from the
radial solutions. Its action is independent of the choice of frame by
the two-sided uniqueness theorem. -/
def Channel.operator (c : Channel) (hM : 0 < M) : Ports ≃ₗᵢ[ℂ] Ports :=
  block (Classical.choice (frame_exists c.degree hM c.positive)) hM

/-- The operator agrees with the traces of every scattering solution. -/
theorem Channel.traces (c : Channel) (hM : 0 < M) {v : Ports} {m n : Mode} {T R : ℂ}
    (h : State c.degree M c.frequency m n (v 0) (v 1) T R) :
    c.operator hM v 0 = R ∧ c.operator hM v 1 = T := by
  let P := Classical.choice (frame_exists c.degree hM c.positive)
  have a := (P.ports_iff_outputs hM h.re h.im h.horizon).mp h.infinity
  exact ⟨a.2.symm, a.1.symm⟩

/-- Realise any incoming pair by an actual two-form in the prescribed
channel, with both boundary traces and both vacuum laws. -/
theorem Channel.realise (c : Channel) (hM : 0 < M) (v : Ports) :
    ∃ m n, Harmonic c.degree M c.frequency m n (v 0) (v 1)
      (c.operator hM v 1) (c.operator hM v 0) ∧
      ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
        Vacuum (schwarzschild M) (c.field M m n) x := by
  obtain ⟨m,n,T,R,h⟩ := harmonic_exists c.degree hM c.positive (v 0) (v 1)
  have e := c.traces hM (v := v) h.state
  refine ⟨m,n, by rw [e.1, e.2]; exact h, ?_⟩
  intro x hr hs
  have a := h.fields hM c.order c.phase hr hs
  unfold field
  split_ifs
  · exact a.2
  · exact a.1

/-- The radial power space of a discrete angular and frequency family. -/
abbrev PowerSpace (ι : Type*) := lp (fun _ : ι => Ports) 2

variable {ι : Type*}

/-- Apply a family of isometries to square-summable data. -/
def lift (U : ι → Ports ≃ₗᵢ[ℂ] Ports) (a : PowerSpace ι) : PowerSpace ι :=
  ⟨fun i => U i (a i), Memℓp.of_norm (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp a).norm)⟩

/-- Unitary direct sum over all listed channels, including an infinite
family. Each input is square summable with no finite-support condition. -/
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

/-- The scattering isometry preserves the full complex pairing, hence
relative-phase interference as well as total power. -/
theorem interference (c : ι → Channel) (hM : 0 < M) (a b : PowerSpace ι) :
    inner ℂ (scattering c hM a) (scattering c hM b) = inner ℂ a b :=
  (scattering c hM).inner_map_map a b

/-- The direct-sum operator simultaneously realises all channels of
the input data through radial solutions and vacuum Maxwell fields. -/
theorem realise_all (c : ι → Channel) (hM : 0 < M) (a : PowerSpace ι) :
    ∃ m n : ι → Mode, ∀ i, Harmonic (c i).degree M (c i).frequency (m i) (n i)
      (a i 0) (a i 1) (scattering c hM a i 1) (scattering c hM a i 0) ∧
      ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
        Vacuum (schwarzschild M) ((c i).field M (m i) (n i)) x := by
  choose m n hm using fun i => (c i).realise hM (a i)
  exact ⟨m,n,hm⟩

end PhyslibElectromagnetism.Curved.SphericalWave
