/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Coherence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

/-!
# Single-mode photon detection and emission

Work in the interaction picture at resonance, with rotating-wave Hamiltonian
`H/ħ = g(a†σ₋ + aσ₊)`, real coupling g in rad/s and time in seconds.
We assume the bosonic number-basis matrix elements and the Born rule.
A ground-state two-level probe registers a binary event. An ideal
number-resolving detector measures photon number over an entire gate.
These are distinct experiments.

The resonant block is adapted from QMKitChecks/Cavity.lean at
adba4ab1d2e9a4741fa63ff2a57715703d11b267 (MIT, copyright 2026 Tony Yan,
see LICENSE-QMKit). The independent amplitude filter follows
PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.lean at
c905fd1873f514270a8358690cbd97b1ae4a8771 (Apache 2.0).
Those projects have separate Lake roots. Here we also need uniqueness,
infinite photon-number sums and error control for a finite gate.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Detection
open Complex

/-- Interaction-picture Schrödinger equation with total excitation N.
From ground and n photons take N = n. From excited and n photons take
N = n + 1. The first amplitude refers to the initial atomic level.
At N = 0 the unused second component stays zero if initially zero. -/
def Coupled (g : ℝ) (N : ℕ) (x y : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt x (-I * ↑(g * √(N : ℝ)) * y t) t ∧
    HasDerivAt y (-I * ↑(g * √(N : ℝ)) * x t) t

/-- Survival amplitude for a unit basis state. -/
def stay (g : ℝ) (N : ℕ) (t : ℝ) : ℂ := Real.cos (g * √(N : ℝ) * t)

/-- Amplitude for a simultaneous atomic transition and photon exchange. -/
def exchange (g : ℝ) (N : ℕ) (t : ℝ) : ℂ := -I * Real.sin (g * √(N : ℝ) * t)

/-- The resonant pair evolves under the microscopic coupling, including
the zero-coupling and vacuum cases. -/
theorem coupled_solution (g : ℝ) (N : ℕ) :
    Coupled g N (stay g N) (exchange g N) ∧ stay g N 0 = 1 ∧ exchange g N 0 = 0 := by
  refine ⟨?_, by simp [stay], by simp [exchange]⟩
  intro t
  have h : HasDerivAt (fun t : ℝ => g * √(N : ℝ) * t) (g * √(N : ℝ)) t := by
    simpa using (hasDerivAt_id' t).const_mul (g * √(N : ℝ))
  constructor
  · refine h.cos.ofReal_comp.congr_deriv ?_
    rw [exchange]
    simp only [ofReal_neg, ofReal_mul]
    linear_combination -(↑g * ↑(√(N : ℝ)) * ↑(Real.sin (g * √(N : ℝ) * t))) * I_sq
  · refine (h.sin.ofReal_comp.const_mul (-I)).congr_deriv ?_
    rw [stay]
    push_cast
    ring

variable {g : ℝ} {N : ℕ} {x y : ℝ → ℂ}

private theorem invariant (h : Coupled g N x y) (t : ℝ) :
    stay g N t * x t - exchange g N t * y t = x 0 := by
  have hd (s : ℝ) : HasDerivAt (stay g N * x - exchange g N * y) 0 s := by
    obtain ⟨hc,hs⟩ := (coupled_solution g N).1 s
    exact ((hc.mul (h s).1).sub (hs.mul (h s).2)).congr_deriv (by ring)
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [Pi.sub_apply, Pi.mul_apply, (coupled_solution g N).2.1,
    (coupled_solution g N).2.2, one_mul, zero_mul, sub_zero] using e

/-- Every solution with initially unoccupied second state gives the
same transition probability. This also handles arbitrary initial
amplitudes in a superposition of photon numbers. -/
theorem Coupled.born (h : Coupled g N x y) (hy : y 0 = 0) (t : ℝ) :
    normSq (y t) = normSq (x 0) * Real.sin (g * √(N : ℝ) * t) ^ 2 := by
  have a := invariant h t
  have b := invariant (show Coupled g N y x from fun s => ⟨(h s).2,(h s).1⟩) t
  have d := invariant (coupled_solution g N).1 t
  rw [hy] at b
  rw [(coupled_solution g N).2.1] at d
  have e : y t = x 0 * exchange g N t := by
    linear_combination exchange g N t * a + stay g N t * b - y t * d
  rw [e, exchange, normSq_mul, normSq_mul, normSq_neg, normSq_I, one_mul,
    normSq_ofReal, sq]

/-- In vacuum an initially excited atom can emit into the mode, whereas
a ground-state probe never clicks. This is reversible single-mode
spontaneous emission, without any continuum or decay-rate hypothesis. -/
theorem vacuum (g t : ℝ) :
    normSq (exchange g 1 t) = Real.sin (g*t) ^ 2 ∧ normSq (exchange g 0 t) = 0 := by
  simp only [exchange, normSq_mul, normSq_neg, normSq_I, normSq_ofReal, sq]
  simp

/-- Annihilation in the number basis, acting coefficient by coefficient.
Hilbert-space domain questions are separate from these identities. -/
def annihilate (u : ℕ → ℂ) (n : ℕ) : ℂ := (√((n : ℝ) + 1) : ℝ) * u (n+1)

/-- Creation has no vacuum component. -/
def create (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (√((n : ℝ) + 1) : ℝ) * u n

/-- The same ladder coefficients as the coherent eigenstate give the
identity commutator. At n = 0 the second product vanishes. -/
theorem ladder_commutator (u : ℕ → ℂ) (n : ℕ) :
    annihilate (create u) n - create (annihilate u) n = u n := by
  have sqr (m : ℕ) : (↑(√((m : ℝ) + 1)) : ℂ) * ↑(√((m : ℝ) + 1)) = m + 1 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [annihilate, create, ← mul_assoc, sqr]
  cases n with
  | zero => simp [create]
  | succ n =>
    rw [create, annihilate, ← mul_assoc, sqr]
    push_cast
    ring

/-- A normalised single-mode annihilation eigenstate with eigenvalue α.
The squared modulus of α has units of photons per gate. -/
structure Coherent (a : ℕ → ℂ) (α : ℂ) : Prop where
  normalised : HasSum (fun n => normSq (a n)) 1
  lower (n : ℕ) : annihilate a n = α * a n

/-- Canonical coherent-state amplitudes, with the vacuum phase fixed. -/
def amplitudes (α : ℂ) (n : ℕ) : ℂ :=
  (√(Real.exp (-normSq α) / n.factorial) : ℝ) * α ^ n

/-- The Born weights are the Poisson masses, including α = 0. -/
theorem amplitudes_born (α : ℂ) (n : ℕ) :
    normSq (amplitudes α n) =
      Real.exp (-normSq α) * (normSq α ^ n / n.factorial) := by
  rw [amplitudes, normSq_mul, normSq_ofReal, Real.mul_self_sqrt (by positivity), map_pow]
  ring

/-- There is a normalised eigenstate for every complex field amplitude. -/
theorem coherent_amplitudes (α : ℂ) : Coherent (amplitudes α) α := by
  constructor
  · have h := (NormedSpace.expSeries_div_hasSum_exp (normSq α)).mul_left
      (Real.exp (-normSq α))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun (amplitudes_born α)
  · intro n
    have hs : √((n : ℝ) + 1) * √(Real.exp (-normSq α) / (n+1).factorial) =
        √(Real.exp (-normSq α) / n.factorial) := by
      rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
      push_cast
      congr 1
      field_simp
    rw [annihilate, amplitudes, amplitudes, ← mul_assoc, ← ofReal_mul, hs, pow_succ]
    ring

variable {a : ℕ → ℂ} {α : ℂ}

/-- The lowering equation forces a recurrence for successive Born weights. -/
theorem Coherent.recurrence (h : Coherent a α) (n : ℕ) :
    ((n : ℝ) + 1) * normSq (a (n+1)) = normSq α * normSq (a n) := by
  have e := congrArg normSq (h.lower n)
  rwa [annihilate, normSq_mul, normSq_mul, normSq_ofReal, Real.mul_self_sqrt (by positivity)] at e

/-- First and second raw moments exist and follow from the eigenstate
equation and normalisation alone, without an assumed counting distribution. -/
theorem Coherent.moments (h : Coherent a α) :
    HasSum (fun n : ℕ => (n : ℝ) * normSq (a n)) (normSq α) ∧
    HasSum (fun n : ℕ => (n : ℝ)^2 * normSq (a n)) (normSq α ^ 2 + normSq α) := by
  have m : HasSum (fun n : ℕ => (n : ℝ) * normSq (a n)) (normSq α) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have e := h.normalised.mul_left (normSq α)
    rw [mul_one] at e
    exact e.congr_fun (fun n => by push_cast; exact h.recurrence n)
  refine ⟨m, ?_⟩
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    sub_zero]
  rw [show normSq α ^ 2 + normSq α = normSq α * (normSq α + 1) by ring]
  refine ((m.add h.normalised).mul_left (normSq α)).congr_fun ?_
  intro n
  push_cast
  rw [sq, mul_assoc, h.recurrence]
  ring

/-- Ideal number-resolving counts in one gate obey the optical square
law and have shot-noise variance equal to their mean. -/
theorem Coherent.shot_noise (h : Coherent a α) :
    HasSum (fun n : ℕ => (n : ℝ) * normSq (a n)) (normSq α) ∧
    HasSum (fun n : ℕ => ((n : ℝ) - normSq α)^2 * normSq (a n)) (normSq α) := by
  obtain ⟨m,s⟩ := h.moments
  have v := (s.sub (m.mul_left (2 * normSq α))).add (h.normalised.mul_left (normSq α ^ 2))
  rw [show normSq α ^ 2 + normSq α - 2 * normSq α * normSq α +
      normSq α ^ 2 * 1 = normSq α by ring] at v
  exact ⟨m, v.congr_fun (fun _ => by ring)⟩

/-- Loss acts linearly on the coherent amplitude. For a port amplitude
u in √W, efficiency η and gate duration T, take scale = η T / (ħω).
Thus the squared amplitude is in detected photons per gate. -/
def filtered (scale : ℝ) (u : ℂ) : ℂ := (√scale : ℝ) * u

/-- Amplitude attenuation scales the photon number by the power factor. -/
theorem filtered_sq (u : ℂ) {scale : ℝ} (hs : 0 ≤ scale) :
    normSq (filtered scale u) = scale * ‖u‖ ^ 2 := by
  rw [filtered, normSq_mul, normSq_ofReal, Real.mul_self_sqrt hs, normSq_eq_norm_sq]

open scoped InnerProductSpace

/-- In a single coherent mode the sum port of a balanced combiner has
mean and variance equal to its interference fringe in detected photons.
Apply also with phase shifted by π for the other port. -/
theorem port_counts (u v k : ℂ) (δ scale : ℝ) (hk : ‖k‖^2 = 1/2) (hs : 0 ≤ scale)
    (h : Coherent a (filtered scale (k • (u + exp (δ*I) • v)))) :
    let mean := scale * Interference.port ‖u‖ ‖v‖ (Interference.contrast u v)
      (δ + arg ⟪u,v⟫_ℂ)
    HasSum (fun n : ℕ => (n : ℝ) * normSq (a n)) mean ∧
    HasSum (fun n : ℕ => ((n : ℝ) - mean)^2 * normSq (a n)) mean := by
  have e := h.shot_noise
  rwa [filtered_sq _ hs, (Interference.from_fields u v k δ hk).1] at e

private theorem sin_error (z : ℝ) :
    0 ≤ z^2 - Real.sin z ^ 2 ∧ z^2 - Real.sin z ^ 2 ≤ z^4 / 3 := by
  refine ⟨sub_nonneg.mpr Real.sin_sq_le_sq, ?_⟩
  calc
    z^2 - Real.sin z ^ 2 = (z - Real.sin z) * (z + Real.sin z) := by ring
    _ ≤ |z - Real.sin z| * |z + Real.sin z| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |z|^3 / 6 * (|z| + |z|) :=
      mul_le_mul (Real.abs_sub_sin_le z)
        ((abs_add_le _ _).trans (add_le_add le_rfl Real.abs_sin_le_abs))
        (abs_nonneg _) (by positivity)
    _ = z^4 / 3 := by
      rw [show |z|^3 / 6 * (|z| + |z|) = (|z|^2)^2 / 3 by ring, sq_abs]
      ring

/-- Finite-time error of replacing a two-level probe by a weak probe.
In a basis state the leading probability is (gt)²n for absorption and
(gt)²(n + 1) for emission. The excess one is the vacuum contribution. -/
theorem Coupled.weak_error (h : Coupled g N x y) (hy : y 0 = 0) (t : ℝ) :
    0 ≤ (g*t)^2 * N * normSq (x 0) - normSq (y t) ∧
    (g*t)^2 * N * normSq (x 0) - normSq (y t) ≤
      (g*t)^4 / 3 * (N : ℝ)^2 * normSq (x 0) := by
  rw [h.born hy]
  have e : (g * √(N : ℝ) * t)^2 = (g*t)^2 * N := by
    rw [mul_right_comm, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨hl,hu⟩ := sin_error (g * √(N : ℝ) * t)
  rw [e] at hl
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, e] at hu
  rw [mul_comm (normSq (x 0)), ← sub_mul]
  refine ⟨mul_nonneg hl (normSq_nonneg _), mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _)⟩
  exact hu.trans_eq (by ring)

/-- Atomic probe with arbitrary incident photon amplitudes. Use d = 0
for a ground-state absorber and d = 1 for an excited emitter. -/
structure Probe (a : ℕ → ℂ) (g : ℝ) (d : ℕ) where
  initial : ℕ → ℝ → ℂ
  changed : ℕ → ℝ → ℂ
  coupled (n : ℕ) : Coupled g (n+d) (initial n) (changed n)
  starts (n : ℕ) : initial n 0 = a n
  empty (n : ℕ) : changed n 0 = 0

/-- A probe exists for all inputs, including vacuum and nonzero coupling. -/
def evolve (a : ℕ → ℂ) (g : ℝ) (d : ℕ) : Probe a g d where
  initial n t := a n * stay g (n+d) t
  changed n t := a n * exchange g (n+d) t
  coupled n t := by
    obtain ⟨u,v⟩ := (coupled_solution g (n+d)).1 t
    exact ⟨(u.const_mul _).congr_deriv (by ring), (v.const_mul _).congr_deriv (by ring)⟩
  starts n := by simp [stay]
  empty n := by simp [exchange]

variable {d : ℕ}

/-- Born probability summed over orthogonal outgoing photon numbers. -/
def Probe.probability (p : Probe a g d) (t : ℝ) : ℝ :=
  ∑' n, normSq (p.changed n t)

/-- For coherent input the transition sum converges and has a certified
fourth-order remainder, uniformly over all photon numbers. The leading
coefficient changes from the mean to the mean plus one on excitation. -/
theorem Probe.error (p : Probe a g d) (h : Coherent a α) (t : ℝ) :
    Summable (fun n => normSq (p.changed n t)) ∧
    0 ≤ (g*t)^2 * (normSq α + d) - p.probability t ∧
    (g*t)^2 * (normSq α + d) - p.probability t ≤
      (g*t)^4 / 3 * ((normSq α + d)^2 + normSq α) := by
  obtain ⟨m,s⟩ := h.moments
  have main : HasSum (fun n : ℕ => (g*t)^2 * ↑(n+d) * normSq (a n))
      ((g*t)^2 * (normSq α + d)) := by
    have e := (m.add (h.normalised.mul_left (d : ℝ))).mul_left ((g*t)^2)
    rw [mul_one] at e
    exact e.congr_fun (fun n => by push_cast; ring)
  have rest : HasSum (fun n : ℕ => (g*t)^4 / 3 * (↑(n+d) : ℝ)^2 * normSq (a n))
      ((g*t)^4 / 3 * ((normSq α + d)^2 + normSq α)) := by
    have e := ((s.add (m.mul_left (2 * (d : ℝ)))).add
      (h.normalised.mul_left ((d : ℝ)^2))).mul_left ((g*t)^4 / 3)
    rw [show normSq α ^ 2 + normSq α + 2 * (d : ℝ) * normSq α + (d : ℝ)^2 * 1 =
      (normSq α + d)^2 + normSq α by ring] at e
    exact e.congr_fun (fun n => by push_cast; ring)
  have hb (n : ℕ) := (p.coupled n).weak_error (p.empty n) t
  simp only [p.starts] at hb
  have sum : Summable (fun n => normSq (p.changed n t)) :=
    Summable.of_nonneg_of_le (fun _ => normSq_nonneg _)
      (fun n => sub_nonneg.mp (hb n).1) main.summable
  have diff := main.sub sum.hasSum
  exact ⟨sum, diff.nonneg (fun n => (hb n).1), hasSum_le (fun n => (hb n).2) diff rest⟩

open Filter Topology

/-- The actual short-time transition coefficient. Absorption gives the
square law and the difference for emission is g² even at zero input.
The limit is through nonzero gate durations. -/
theorem Probe.short_time (p : Probe a g d) (h : Coherent a α) :
    Tendsto (fun t => p.probability t / t^2) (𝓝[≠] 0) (𝓝 (g^2 * (normSq α + d))) := by
  let c := g^4 / 3 * ((normSq α + d)^2 + normSq α)
  have lim : Tendsto (fun t : ℝ => g^2 * (normSq α + d) - c * t^2) (𝓝[≠] 0)
      (𝓝 (g^2 * (normSq α + d))) := by
    have hc : Continuous (fun t : ℝ => g^2 * (normSq α + d) - c * t^2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (hc.tendsto 0)
  have nz : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [nz] with t ht
    rw [le_div_iff₀ (sq_pos_of_ne_zero ht)]
    dsimp [c]
    linarith only [(p.error h t).2.2]
  · filter_upwards [nz] with t ht
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
    linarith only [(p.error h t).2.1]

/-- The change probability lies in [0,1] for every normalised input,
including non-coherent fields and arbitrary interaction times. -/
theorem Probe.bounds (p : Probe a g d) (h : HasSum (fun n => normSq (a n)) 1)
    (t : ℝ) : 0 ≤ p.probability t ∧ p.probability t ≤ 1 := by
  have le (n : ℕ) : normSq (p.changed n t) ≤ normSq (a n) := by
    rw [(p.coupled n).born (p.empty n), p.starts]
    exact mul_le_of_le_one_right (normSq_nonneg _)
      (by linarith only [Real.sin_sq_add_cos_sq (g * √((n+d : ℕ) : ℝ) * t),
        sq_nonneg (Real.cos (g * √((n+d : ℕ) : ℝ) * t))])
  have e := (Summable.of_nonneg_of_le (fun _ => normSq_nonneg _) le h.summable).hasSum
  exact ⟨e.nonneg (fun _ => normSq_nonneg _), hasSum_le le e h⟩

/-- Componentwise Schrödinger evolution for the full single-mode resonant
Jaynes–Cummings interaction in the number basis. Here e and b are the
excited and ground amplitudes respectively. Neither a photon cutoff nor
a single occupied excitation sector is assumed. -/
def JaynesCummings (g : ℝ) (e b : ℕ → ℝ → ℂ) : Prop :=
  ∀ n t, HasDerivAt (e n) (-I * g * annihilate (fun i => b i t) n) t ∧
         HasDerivAt (b n) (-I * g * create (fun i => e i t) n) t

variable {e b : ℕ → ℝ → ℂ}

/-- The ladder Hamiltonian splits exactly into the dark vacuum and
independent doublets. The coefficient √(n+1) enters both directions. -/
theorem jaynesCummings_iff :
    JaynesCummings g e b ↔
      (∀ t, HasDerivAt (b 0) 0 t) ∧ ∀ n, Coupled g (n+1) (e n) (b (n+1)) := by
  constructor
  · intro h
    refine ⟨fun t => by simpa [create] using (h 0 t).2, ?_⟩
    intro n t
    constructor
    · apply (h n t).1.congr_deriv
      rw [annihilate]
      push_cast
      ring
    · apply (h (n+1) t).2.congr_deriv
      rw [create]
      push_cast
      ring
  · rintro ⟨dark,pairs⟩ n t
    constructor
    · apply (pairs n t).1.congr_deriv
      rw [annihilate]
      push_cast
      ring
    · cases n with
      | zero => simpa [create] using dark t
      | succ n =>
        apply (pairs n t).2.congr_deriv
        rw [create]
        push_cast
        ring

/-- For each incident field the full equations admit both atomic
preparations used in the detection and emission limits. -/
theorem jaynesCummings_solutions (a : ℕ → ℂ) (g : ℝ) :
    (∃ e b, JaynesCummings g e b ∧ (∀ n, e n 0 = 0) ∧ (∀ n, b n 0 = a n)) ∧
    (∃ e b, JaynesCummings g e b ∧ (∀ n, e n 0 = a n) ∧ (∀ n, b n 0 = 0)) := by
  constructor
  · let p := evolve a g 0
    refine ⟨fun n => p.changed (n+1), p.initial, jaynesCummings_iff.mpr ⟨?_, ?_⟩,
      fun n => p.empty (n+1), p.starts⟩
    · intro t
      simpa using (p.coupled 0 t).1
    · intro n t
      exact ⟨(p.coupled (n+1) t).2, (p.coupled (n+1) t).1⟩
  · let p := evolve a g 1
    let b : ℕ → ℝ → ℂ
      | 0 => fun _ => 0
      | n+1 => p.changed n
    refine ⟨p.initial, b, jaynesCummings_iff.mpr ⟨fun t => hasDerivAt_const t 0, p.coupled⟩,
      p.starts, ?_⟩
    rintro (_ | n)
    · rfl
    · exact p.empty n

/-- Restrict a solution with an initially excited atom to its emission
sectors. There is no initial population in the ground level. -/
def JaynesCummings.emitter (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = a n) (hb : ∀ n, b n 0 = 0) : Probe a g 1 where
  initial := e
  changed n := b (n+1)
  coupled := (jaynesCummings_iff.mp h).2
  starts := he
  empty n := hb (n+1)

/-- Restrict a solution with an initially ground-state atom to its
absorption sectors. A vacuum input cannot excite the atom. -/
def JaynesCummings.absorber (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = 0) (hb : ∀ n, b n 0 = a n) : Probe a g 0 where
  initial := b
  changed
    | 0 => fun _ => 0
    | n+1 => e n
  coupled n t := by
    cases n with
    | zero =>
      constructor
      · simpa using (jaynesCummings_iff.mp h).1 t
      · simpa using (hasDerivAt_const t (0 : ℂ))
    | succ n =>
      obtain ⟨u,v⟩ := (jaynesCummings_iff.mp h).2 n t
      exact ⟨v,u⟩
  starts := hb
  empty n := by cases n <;> simp [he]

/-- Starting with a ground-state atom at the sum port, the total excited
population divided by time squared tends to the classical interference
fringe times g² and the photon conversion factor. This derives the
weak-probe square law directly from the coupled amplitudes. -/
theorem JaynesCummings.port_limit (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = 0) (hb : ∀ n, b n 0 = a n)
    (u v k : ℂ) (δ scale : ℝ) (hk : ‖k‖^2 = 1/2) (hs : 0 ≤ scale)
    (ha : Coherent a (filtered scale (k • (u + exp (δ*I) • v)))) :
    Tendsto (fun t => (∑' n, normSq (e n t)) / t^2) (𝓝[≠] 0)
      (𝓝 (g^2 * (scale * Interference.port ‖u‖ ‖v‖ (Interference.contrast u v)
        (δ + arg ⟪u,v⟫_ℂ)))) := by
  let p := h.absorber he hb
  have eq (t : ℝ) : p.probability t = ∑' n, normSq (e n t) := by
    have sum := (p.error ha t).1.hasSum
    have tail := (hasSum_nat_add_iff' 1).mpr sum
    change HasSum (fun n => normSq (e n t))
      (p.probability t - ∑ i ∈ Finset.range 1, normSq (p.changed i t)) at tail
    rw [Finset.sum_range_one, show p.changed 0 t = 0 from rfl, map_zero, sub_zero] at tail
    exact tail.tsum_eq.symm
  have lim := p.short_time ha
  simp only [eq, Nat.cast_zero, add_zero, filtered_sq _ hs,
    (Interference.from_fields u v k δ hk).1] at lim
  exact lim

/-- An initially excited atom emits with a short-time coefficient
g²(‖α‖² + 1). The coefficient remains g² for a vacuum input. -/
theorem JaynesCummings.emission_limit (h : JaynesCummings g e b)
    (he : ∀ n, e n 0 = a n) (hb : ∀ n, b n 0 = 0) (ha : Coherent a α) :
    Tendsto (fun t => (∑' n, normSq (b n t)) / t^2) (𝓝[≠] 0)
      (𝓝 (g^2 * (normSq α + 1))) := by
  let p := h.emitter he hb
  have hd := (jaynesCummings_iff.mp h).1
  have eq (t : ℝ) : p.probability t = ∑' n, normSq (b n t) := by
    have dark := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hb] at dark
    have sum := (p.error ha t).1.hasSum
    have full := (hasSum_nat_add_iff (f := fun n => normSq (b n t)) 1).mp sum
    rw [Finset.sum_range_one, dark, map_zero, add_zero] at full
    exact full.tsum_eq.symm
  simpa only [eq, Nat.cast_one] using p.short_time ha

end PhyslibElectromagnetism.Detection
