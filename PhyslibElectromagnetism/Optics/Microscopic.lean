/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Medium
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Module

/-!
# Resonant dipole coupling and repeated interactions

Time is in seconds, angular frequencies and rates in s⁻¹. The two-level
Hamiltonian in units of ℏ is diag(ω,0) + 2b cos(ωt) σᵧ. This is a classical
monochromatic field at the atom, with the dipole phase chosen to agree with
the real resonant sector of `Laser.generator`. The drive is constant in
amplitude. In the resonant doublet convention of QMKitChecks.Cavity,
the corresponding half Rabi frequency is b = g√(n+1).

The plane wave calculation and oscillatory correction adapt the strategy of
PhyslibQuantumMechanics.Dynamics.BraggLadder (Tony Yan, Apache 2.0),
here for two temporal sidebands instead of the momentum ladder.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Laser.Microscopic

open Complex Set

/-- Unit phasor of angular frequency w. -/
def phase (w t : ℝ) : ℂ := Complex.exp (I * w * t)

private theorem dphase (w t : ℝ) :
    HasDerivAt (phase w) (I * w * phase w t) t := by
  unfold phase
  simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (I * w)).cexp

private theorem phase_norm (w t : ℝ) : ‖phase w t‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem sidebands (w t : ℝ) :
    phase w t * (2 * Real.cos (w*t) : ℂ) = 1 + phase (2*w) t ∧
    (1 + phase (-(2*w)) t) * phase w t = 2 * Real.cos (w*t) := by
  have e (u v : ℝ) : phase u t * phase v t = phase (u+v) t := by
    simp only [phase, ← Complex.exp_add, ofReal_add]
    congr 1
    ring
  have c : 2 * (Real.cos (w*t) : ℂ) = phase w t + phase (-w) t := by
    rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    unfold phase
    push_cast
    congr 2 <;> ring
  rw [c, mul_add, add_mul, e, e, e, add_neg_cancel, ← two_mul, one_mul,
    show -(2*w)+w = -w by ring, show phase 0 t = 1 by simp [phase], add_comm]
  exact ⟨rfl, rfl⟩

/-- Schrödinger equation for the lab amplitudes (excited first) of
a resonantly driven dipole, before any rotating-wave approximation. -/
def Dipole (ω b : ℝ) (a y : ℝ → ℂ) (t : ℝ) : Prop :=
  HasDerivAt a (-I * ω * a t - b * (2 * Real.cos (ω*t) : ℂ) * y t) t ∧
  HasDerivAt y (b * (2 * Real.cos (ω*t) : ℂ) * a t) t

local notation "Vec" => EuclideanSpace ℝ (Fin 3)

/-- Two levels coupled by the electric dipole interaction in a phase
convention with dipole operator −d σᵧ. H in J, d in C m, E in V/m. -/
def hamiltonian (ℏ ω : ℝ) (d E : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ℏ * ω, -I * inner ℝ d E; I * inner ℝ d E, 0]

/-- Evaluate iℏψ′ = Hψ at a fixed atom in a three-dimensional electric
field with local quadratures A,B, as in Maxwell3D.instant. Choose the
time origin so the sine quadrature has zero projection on the dipole
(e.g. B = 0). The resulting half Rabi rate is d·A/(2ℏ). -/
theorem of_schrodinger {ℏ ω t : ℝ} (hℏ : 0 < ℏ)
    {d A B : Vec} (hs : inner ℝ d B = 0)
    {ψ : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ} (hv : HasDerivAt ψ v t)
    (h : (I * ℏ) • v = (hamiltonian ℏ ω d
      (Real.cos (ω*t) • A + Real.sin (ω*t) • B)).mulVec (ψ t)) :
    Dipole ω (inner ℝ d A / (2*ℏ)) (fun s => ψ s 0) (fun s => ψ s 1) t := by
  have hnon : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ.ne'
  have hm : I * (ℏ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hnon
  have c (j : Fin 2) := congrFun h j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hamiltonian, inner_add_right, real_inner_smul_right, hs, mul_zero, add_zero] at c
  constructor
  · apply ((hasDerivAt_pi.mp hv) 0).congr_deriv
    apply mul_left_cancel₀ hm
    rw [c]
    norm_num
    field_simp
    linear_combination ((ω : ℂ) * ℏ * ψ t 0) * I_sq
  · apply ((hasDerivAt_pi.mp hv) 1).congr_deriv
    apply mul_left_cancel₀ hm
    rw [c]
    norm_num
    field_simp

/-- Exact equations in the interaction picture, including both fast terms. -/
theorem interaction {ω b t : ℝ} {a y : ℝ → ℂ} (h : Dipole ω b a y t) :
    let x := fun s => phase ω s * a s
    HasDerivAt x (-(b : ℂ) * (1 + phase (2*ω) t) * y t) t ∧
    HasDerivAt y (b * (1 + phase (-(2*ω)) t) * x t) t := by
  constructor
  · apply ((dphase ω t).mul h.1).congr_deriv
    rw [← (sidebands ω t).1]
    ring
  · apply h.2.congr_deriv
    dsimp
    rw [← (sidebands ω t).2]
    ring

/-- Probability is conserved on any interval carrying a differentiable
lab solution. No assumption of unit norm at later times is needed. -/
theorem conservation {ω b T : ℝ} {a y : ℝ → ℂ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, Dipole ω b a y t) :
    ‖a T‖ ^ 2 + ‖y T‖ ^ 2 = ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2 := by
  have d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => ‖a s‖ ^ 2 + ‖y s‖ ^ 2) 0 t := by
    intro t ht
    apply ((h t ht).1.norm_sq.add (h t ht).2.norm_sq).congr_deriv
    simp only [Complex.inner, mul_re, mul_im, sub_re, sub_im, neg_re, neg_im,
      Complex.conj_re, Complex.conj_im, I_re, I_im, ofReal_re, ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (f' := fun _ => 0) (fun t ht => (d t ht).hasDerivWithinAt)
    (fun _ _ => by simp) T (right_mem_Icc.mpr hT)

/-- Amplitudes of the resonant rotating-wave approximation, in the
interaction picture. For instance x = cos(bt), y = sin(bt). -/
def Rotating (b : ℝ) (x y : ℝ → ℂ) (t : ℝ) : Prop :=
  HasDerivAt x (-(b : ℂ) * y t) t ∧ HasDerivAt y ((b : ℂ) * x t) t

private def coPhase (σ : ℂ) (b t : ℝ) := Complex.exp (-σ * b * t)

private theorem dcoPhase (σ : ℂ) (b t : ℝ) :
    HasDerivAt (coPhase σ b) (-σ * b * coPhase σ b t) t := by
  unfold coPhase
  simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (-σ * b)).cexp

private theorem coPhase_norm {σ : ℂ} (hσ : σ.re = 0) (b t : ℝ) :
    ‖coPhase σ b t‖ = 1 := by
  simp [coPhase, Complex.norm_exp, hσ]

private def correction (σ : ℂ) (b f : ℝ) (x y : ℝ → ℂ) (t : ℝ) : ℂ :=
  (b : ℂ) * (phase f t * y t + σ * (phase (-f) t * x t))

private theorem correction_bound {σ : ℂ} (hσ : ‖σ‖ = 1)
    (b f t : ℝ) (x y : ℝ → ℂ) {C : ℝ} (hx : ‖x t‖ ≤ C) (hy : ‖y t‖ ≤ C) :
    ‖correction σ b f x y t‖ ≤ |b| * (C+C) := by
  rw [correction, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  simpa only [norm_mul, phase_norm, hσ, one_mul] using add_le_add hy hx

private def corrected (σ : ℂ) (b f : ℝ) (x y z w : ℝ → ℂ) (t : ℝ) :=
  coPhase σ b t * (I * f * (x t - z t + σ * (y t - w t)) + correction σ b f x y t)

private theorem corrected_deriv {σ : ℂ} (hσ : σ ^ 2 = -1)
    {b f t : ℝ} {x y z w : ℝ → ℂ} (hr : Rotating b z w t)
    (hx : HasDerivAt x (-(b : ℂ) * (1 + phase f t) * y t) t)
    (hy : HasDerivAt y (b * (1 + phase (-f) t) * x t) t) :
    HasDerivAt (corrected σ b f x y z w)
      (coPhase σ b t * (correction σ b f (deriv x) (deriv y) t -
        σ * b * correction σ b f x y t)) t := by
  have dc := (((dphase f t).mul hy).add (((dphase (-f) t).mul hx).const_mul σ)).const_mul (b : ℂ)
  have du := ((hx.sub hr.1).add ((hy.sub hr.2).const_mul σ)).const_mul (I * (f : ℂ))
  apply ((dcoPhase σ b t).mul (du.add dc)).congr_deriv
  simp only [correction, hx.deriv, hy.deriv, ofReal_neg, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  linear_combination (-coPhase σ b t * I * f * b * (y t - w t)) * hσ

private theorem slow_bound {c u : ℂ} {b f t : ℝ} (hc : ‖c‖ = |b|)
    (hu : ‖u‖ ≤ 1) : ‖c * (1 + phase f t) * u‖ ≤ 2 * |b| := by
  rw [norm_mul, norm_mul, hc, mul_comm 2]
  have hp : ‖1 + phase f t‖ ≤ 2 := by
    simpa [phase_norm, one_add_one_eq_two] using norm_add_le (1 : ℂ) (phase f t)
  exact (mul_le_of_le_one_right (by positivity) hu).trans
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

private theorem corrected_change {σ : ℂ} (hσ : σ ^ 2 = -1) (hr : σ.re = 0) (hn : ‖σ‖ = 1)
    {b f T : ℝ} (hT : 0 ≤ T) {x y z w : ℝ → ℂ} (hw : ∀ t ∈ Icc 0 T, Rotating b z w t)
    (hxy : ∀ t ∈ Icc 0 T,
      HasDerivAt x (-(b : ℂ) * (1 + phase f t) * y t) t ∧
      HasDerivAt y (b * (1 + phase (-f) t) * x t) t)
    (hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ 1 ∧ ‖y t‖ ≤ 1) :
    ‖corrected σ b f x y z w T - corrected σ b f x y z w 0‖ ≤ 6 * b^2 * T := by
  let D := fun t => coPhase σ b t * (correction σ b f (deriv x) (deriv y) t -
    σ * b * correction σ b f x y t)
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (corrected σ b f x y z w) (D t) t :=
    fun t ht => corrected_deriv hσ (hw t ht) (hxy t ht).1 (hxy t ht).2
  have bound : ∀ t ∈ Ico 0 T, ‖D t‖ ≤ 6 * b^2 := by
    intro t ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨dx, dy⟩ := hxy t hi
    obtain ⟨hx, hy⟩ := hb t hi
    have vx : ‖deriv x t‖ ≤ 2 * |b| := by
      rw [dx.deriv]
      exact slow_bound (by simp) hy
    have vy : ‖deriv y t‖ ≤ 2 * |b| := by
      rw [dy.deriv]
      exact slow_bound (by simp) hx
    dsimp [D]
    rw [norm_mul, coPhase_norm hr, one_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (add_le_add (correction_bound hn b f t _ _ vx vy)
      (mul_le_mul_of_nonneg_left (correction_bound hn b f t _ _ hx hy) (abs_nonneg b))).trans
    nlinarith [sq_abs b]
  simpa using norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := D) (fun t ht => (hd t ht).hasDerivWithinAt) bound T (right_mem_Icc.mpr hT)

/-- Error for either circular combination of the amplitudes (σ = ±i).
Assume a normalised lab solution and a rotating-wave solution with matching
initial data through time T ≥ 0. For a positive transition frequency the
bound divided by 2ω vanishes at fixed b,T as ω increases. No damping or
bath approximation enters this estimate. -/
theorem rotating_error {σ : ℂ} (hs : σ = I ∨ σ = -I)
    {ω b T : ℝ} (hT : 0 ≤ T) {a y z w : ℝ → ℂ}
    (h : ∀ t ∈ Icc 0 T, Dipole ω b a y t)
    (hw : ∀ t ∈ Icc 0 T, Rotating b z w t)
    (h0 : ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2 = 1) (hz : z 0 = a 0) (hy : w 0 = y 0) :
    |2*ω| * ‖phase ω T * a T - z T + σ * (y T - w T)‖ ≤ 4 * |b| + 6 * b^2 * T := by
  obtain ⟨hσ, hr, hn⟩ : σ ^ 2 = -1 ∧ σ.re = 0 ∧ ‖σ‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  let x := fun t => phase ω t * a t
  have hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ 1 ∧ ‖y t‖ ≤ 1 := by
    intro t ht
    have he := (conservation ht.1 (fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩)).trans h0
    dsimp [x]
    rw [norm_mul, phase_norm, one_mul]
    constructor <;> nlinarith [sq_nonneg ‖a t‖, sq_nonneg ‖y t‖]
  have hc := corrected_change hσ hr hn hT hw (fun t ht => interaction (h t ht)) hb
  let F := fun t => coPhase σ b t * correction σ b (2*ω) x y t
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : ‖F t‖ ≤ |b| * (1+1) := by
    dsimp [F]
    rw [norm_mul, coPhase_norm hr, one_mul]
    exact correction_bound hn b (2*ω) t x y (hb t ht).1 (hb t ht).2
  have hx : x 0 = a 0 := by simp [x, phase]
  let Z := corrected σ b (2*ω) x y z w
  have eq : coPhase σ b T * (I * ((2*ω : ℝ) : ℂ) * (x T - z T + σ * (y T - w T))) =
      Z T - Z 0 + (F 0 - F T) := by
    dsimp only [Z, corrected, F]
    rw [hx, hz, hy]
    ring
  have H := (norm_add_le _ _).trans
    (add_le_add hc ((norm_sub_le _ _).trans (add_le_add
      (hf 0 (left_mem_Icc.mpr hT)) (hf T (right_mem_Icc.mpr hT)))))
  change ‖Z T - Z 0 + (F 0 - F T)‖ ≤ _ at H
  rw [← eq, norm_mul, coPhase_norm hr, one_mul, norm_mul, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at H
  exact H.trans (by linarith)

/-- Resonant Jaynes–Cummings doublet initially excited, with the second
amplitude multiplied by i. Specialisation of QMKitChecks.Cavity.half_turn
(MIT, see LICENSE-QMKit), allowing signed coupling and zero drive. -/
theorem doublet (g : ℝ) (n : ℕ) (t : ℝ) :
    let b := g * Real.sqrt (n+1)
    Rotating b (fun s => Real.cos (b*s)) (fun s => Real.sin (b*s)) t := by
  intro b
  have h : HasDerivAt (fun s : ℝ => b*s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  constructor
  · exact h.cos.ofReal_comp.congr_deriv (by push_cast; ring)
  · exact h.sin.ofReal_comp.congr_deriv (by push_cast; ring)

/-- For an initially excited dipole, the measured excited fraction stays
within (4|b|+6b²T)/ω of the QMKit resonant doublet law at matched drive b.
Here ω > 0 and T ≥ 0. This compares the driven *classical-field* model to
the doublet formula, without claiming truncation of a quantised bath. -/
theorem excitation_error {ω b T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T)
    {a y : ℝ → ℂ} (h : ∀ t ∈ Icc 0 T, Dipole ω b a y t)
    (ha : a 0 = 1) (hy : y 0 = 0) :
    |‖a T‖ ^ 2 - Real.cos (b*T) ^ 2| ≤ (4 * |b| + 6 * b^2 * T) / ω := by
  let x := phase ω T * a T
  let z := fun s => (Real.cos (b*s) : ℂ)
  let w := fun s => (Real.sin (b*s) : ℂ)
  have hw : ∀ t ∈ Icc 0 T, Rotating b z w t := by
    intro t _
    simpa [z, w] using doublet b 0 t
  have h0 : ‖a 0‖ ^ 2 + ‖y 0‖ ^ 2 = 1 := by simp [ha, hy]
  have err (σ : ℂ) (hs : σ = I ∨ σ = -I) :
      2*ω * ‖x - z T + σ * (y T - w T)‖ ≤ 4 * |b| + 6 * b^2 * T := by
    rw [← abs_of_pos (show 0 < 2*ω by positivity)]
    exact rotating_error hs hT h hw h0 (by simp [z, ha]) (by simp [w, hy])
  have hh : 2*ω * ‖x - z T‖ ≤ 4 * |b| + 6 * b^2 * T := by
    have he := (mul_le_mul_of_nonneg_left
      (norm_add_le (x - z T + I * (y T - w T)) (x - z T + -I * (y T - w T)))
      (show 0 ≤ 2*ω by positivity))
    rw [mul_add] at he
    have H := he.trans (add_le_add (err I (.inl rfl)) (err (-I) (.inr rfl)))
    rw [show x - z T + I * (y T - w T) + (x - z T + -I * (y T - w T)) =
      2 * (x - z T) by ring, norm_mul, Complex.norm_ofNat] at H
    linarith
  have hx : ‖x‖ = ‖a T‖ := by simp [x, phase_norm]
  have hz : ‖z T‖ = |Real.cos (b*T)| := by simp only [z, Complex.norm_real, Real.norm_eq_abs]
  have hp : |‖x‖ + ‖z T‖| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), hx, hz]
    have he := (conservation hT h).trans h0
    nlinarith [sq_nonneg ‖y T‖, Real.abs_cos_le_one (b*T)]
  apply (le_div_iff₀ hω).mpr
  rw [← hx, ← sq_abs (Real.cos (b*T)), ← hz,
    show ‖x‖ ^ 2 - ‖z T‖ ^ 2 = (‖x‖ - ‖z T‖) * (‖x‖ + ‖z T‖) by ring, abs_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (abs_norm_sub_norm_le x (z T)) hp (abs_nonneg _) (norm_nonneg _)) hω.le).trans
  linarith

open scoped Matrix.Norms.Frobenius

/-- Real two-level operators on the resonant meridian. -/
abbrev Op := Matrix (Fin 2) (Fin 2) ℝ

/-- One collision at dimensionless exposure r = rate × duration.
This polynomial extends the reduced map to negative r for differentiation.
Only 0 ≤ r ≤ 4 is used as a physical channel. -/
def collision (J : Op) (r : ℝ) (ρ : Op) : Op :=
  let P := J.transpose * J
  let K := 1 - (r/2) • P
  K * ρ * K.transpose + (r - (r/2)^2) • (J * ρ * J.transpose)

/-- Fresh two-state environment, initially pure. When JᵀJ is a projector
and 0 ≤ r ≤ 4, the two outgoing environment components K,L form an
isometry and tracing the environment gives exactly `collision`. -/
theorem dilation (J : Op) (hJ : (J.transpose * J) * (J.transpose * J) = J.transpose * J)
    {r : ℝ} (hr : r ∈ Icc 0 4) :
    ∃ K L : Op, K.transpose * K + L.transpose * L = 1 ∧
      ∀ ρ, collision J r ρ = K * ρ * K.transpose + L * ρ * L.transpose := by
  have h : Real.sqrt (r - (r/2)^2) ^ 2 = r - (r/2)^2 :=
    Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  rw [sq] at h
  refine ⟨1 - (r/2) • (J.transpose * J), Real.sqrt (r - (r/2)^2) • J, ?_, ?_⟩
  · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, h, hJ, one_mul, mul_one]
    module
  · intro ρ
    simp only [collision, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, h]

/-- First-order jump and exact quadratic remainder per collision. -/
theorem collision_expansion (J ρ : Op) (r : ℝ) :
    let P := J.transpose * J
    collision J r ρ = ρ + r • jump J ρ + (r/2)^2 • (P * ρ * P - J * ρ * J.transpose) := by
  simp only [collision, jump, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, Matrix.mul_assoc]
  module

private theorem collision_deriv {ρ : ℝ → Op} {v : Op} (hρ : HasDerivAt ρ v 0)
    (J : Op) (r : ℝ) :
    HasDerivAt (fun t => collision J (r*t) (ρ t)) (v + r • jump J (ρ 0)) 0 := by
  let K := fun t : ℝ => (1 : Op) - (r*t/2) • (J.transpose * J)
  have dr : HasDerivAt (fun t : ℝ => r*t) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
  have dk : HasDerivAt K (-(r/2) • (J.transpose * J)) 0 := by
    apply ((hasDerivAt_const (0 : ℝ) (1 : Op)).sub
      ((dr.div_const 2).smul_const (J.transpose * J))).congr_deriv
    simp
  have q := (dr.sub ((dr.div_const 2).pow 2)).smul ((hρ.const_mul J).mul_const J.transpose)
  have H := ((dk.mul hρ).mul dk).add q
  have e (t : ℝ) : collision J (r*t) (ρ t) = K t * ρ t * K t +
      (r*t-(r*t/2)^2) • (J * ρ t * J.transpose) := by
    simp [collision, K]
  simp_rw [e]
  apply H.congr_deriv
  simp [K, jump, Matrix.mul_assoc]
  module

/-- Real rotation of the closed pair through angle bt. -/
def rotation (b t : ℝ) : Op :=
  Real.cos (b*t) • (1 : Op) + Real.sin (b*t) • (!![0,-1;1,0] : Op)

/-- The first column is the rotating-wave trajectory starting from
the excited level. The second is the same solution rotated by π/2. -/
theorem rotation_solves (b t : ℝ) (j : Fin 2) :
    Rotating b (fun s => rotation b s 0 j) (fun s => rotation b s 1 j) t := by
  have h : HasDerivAt (fun s : ℝ => b*s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  fin_cases j
  · simpa [rotation, Rotating, mul_comm] using And.intro h.cos.ofReal_comp h.sin.ofReal_comp
  · simpa [rotation, Rotating, mul_comm, Pi.neg_def] using
      And.intro h.sin.ofReal_comp.neg h.cos.ofReal_comp

/-- Orthogonality of the resonant propagator. -/
theorem rotation_orthogonal (b t : ℝ) :
    (rotation b t).transpose * rotation b t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq (b*t)]

private theorem rotation_deriv (b : ℝ) :
    HasDerivAt (rotation b) (b • (!![0,-1;1,0] : Op)) 0 := by
  have h : HasDerivAt (fun s : ℝ => b*s) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  apply ((h.cos.smul_const (1 : Op)).add (h.sin.smul_const (!![0,-1;1,0] : Op))).congr_deriv
  simp

/-- One coherent step followed by three fresh environments for pump,
decay and pure dephasing. Use u,d,h ≥ 0, and times t ≥ 0 small enough
that ut, dt, ht/2 ≤ 4. -/
def step (b u d h : ℝ) (ρ : Op) (t : ℝ) : Op :=
  collision !![1,0;0,-1] (h/2*t)
    (collision !![0,0;1,0] (d*t)
      (collision !![0,1;0,0] (u*t) (rotation b t * ρ * (rotation b t).transpose)))

private theorem at_zero (J ρ : Op) : collision J 0 ρ = ρ := by
  simp [collision]

/-- The microscopic step starts at the identity and its derivative
is precisely the generator used by `Laser.bloch` at Ω = 2b. This is
a local statement. The three rates are independent bath inputs. -/
theorem step_generator (b u d h : ℝ) (ρ : Op) :
    step b u d h ρ 0 = ρ ∧
    HasDerivAt (step b u d h ρ) (generator (2*b) u d h ρ) 0 := by
  have ht (t : ℝ) : (rotation b t).transpose = rotation (-b) t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  have h0 (v : ℝ) : rotation v 0 = 1 := by simp [rotation]
  have ha : b • (!![0,-1;1,0] : Op) = !![0,-(2*b)/2;2*b/2,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  constructor
  · simp [step, h0, at_zero]
  · have H := collision_deriv (collision_deriv (collision_deriv
      (((rotation_deriv b).mul_const ρ).mul (rotation_deriv (-b)))
      !![0,1;0,0] u) !![0,0;1,0] d) !![1,0;0,-1] (h/2)
    unfold step
    simp_rw [ht]
    apply H.congr_deriv
    simp only [Pi.mul_apply, neg_smul, ha, h0, mul_zero, one_mul, mul_one, at_zero, generator,
      mul_neg, sub_eq_add_neg]

/-- A channel realised by an isometry into a two-state environment
followed by discarding that environment. -/
def TwoState (F : Op → Op) : Prop :=
  ∃ K L : Op, K.transpose * K + L.transpose * L = 1 ∧
    ∀ ρ, F ρ = K * ρ * K.transpose + L * ρ * L.transpose

/-- For physical exposures (for example u = d = h = t = 1) the full
step uses one orthogonal rotation and three two-state environments. -/
theorem step_dilation (b : ℝ) {u d h t : ℝ}
    (hu : u*t ∈ Icc 0 4) (hd : d*t ∈ Icc 0 4) (hh : h/2*t ∈ Icc 0 4) :
    ∃ R : Op, ∃ A B C : Op → Op,
      R.transpose * R = 1 ∧ TwoState A ∧ TwoState B ∧ TwoState C ∧
      ∀ ρ, step b u d h ρ t = C (B (A (R * ρ * R.transpose))) := by
  refine ⟨rotation b t, collision !![0,1;0,0] (u*t), collision !![0,0;1,0] (d*t),
    collision !![1,0;0,-1] (h/2*t), rotation_orthogonal b t,
    dilation _ ?_ hu, dilation _ ?_ hd, dilation _ ?_ hh, fun _ => rfl⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Directly on a unit-trace state the coherent rotation and three
collisions recover the resonant Bloch rates. The calculation is valid even
outside the physical disk D²+P² ≤ 1 by linear extension. -/
theorem step_bloch (b u d h D P : ℝ) :
    let dx := u-d-(u+d)*D-(2*b)*P
    let dp := (2*b)*D-((u+d)/2+h)*P
    HasDerivAt (step b u d h (state D P)) (!![dx/2,dp/2;dp/2,-dx/2] : Op) 0 :=
  (step_generator b u d h (state D P)).2.congr_deriv (bloch _ _ _ _ _ _)

end PhyslibElectromagnetism.Laser.Microscopic
