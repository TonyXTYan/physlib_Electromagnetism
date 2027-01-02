/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Charged
public import PhyslibElectromagnetism.Curved.Fluid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radiation and the local Lorentz–Abraham–Dirac balance

Flat spacetime with orthonormal axes, signature (−,+,+,+), Gaussian charge,
c = 1. The independent variable τ is proper time. Start with the retarded
point-charge field in the instantaneous rest frame and evaluate the Maxwell
stress on a sphere. The polar axis is the acceleration, and the angular
variable is its direction cosine z. Energy flux is integrated in z after
the azimuthal integral. R is the positive light-cone radius.

For the local balance assume outgoing four-momentum parallel to the
four-velocity, with the radiated rest-frame power just obtained, and a bound
momentum proportional to acceleration with a constant coefficient. The
calculation does not regularise the singular field of a point source. It
does not include curved-spacetime tail or Ricci terms. Units of acceleration
are inverse length, and q² has units of mass times length.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadiationReaction

open Slice Fluid Plasma Set MeasureTheory Filter Matrix
open scoped Topology

local notation "R₁" => (space 0)
local notation "Θ₂" => (space 1)

/-- Liénard–Wiechert field at retarded rest, in the orthonormal
(t,r,θ,φ) frame. The radial term decays as R⁻² and the transverse
electric and azimuthal magnetic components as R⁻¹. -/
def retarded (q α R z : ℝ) (i j : Idx) : ℝ :=
  let e := q / R^2
  let b := q * α * Real.sqrt (1-z^2) / R
  if i = time then if j = R₁ then -e else if j = Θ₂ then -b else 0
  else if i = R₁ then if j = time then e else if j = Θ₂ then b else 0
  else if i = Θ₂ then if j = time then b else if j = R₁ then -b else 0 else 0

/-- Outgoing power per unit direction cosine computed from −T₀ᵣ. -/
def angularPower (q α R z : ℝ) :=
  2 * Real.pi * R^2 * (-stress eta eta (retarded q α R z) time R₁)

/-- The Coulomb component contributes no radial energy flux. Valid on any
positive light-cone radius, including both limiting polar directions. -/
theorem angular_flux (q α : ℝ) {R z : ℝ} (hr : 0 < R) (hz : z ∈ Icc (-1) 1) :
    angularPower q α R z = q^2 * α^2 / 2 * (1-z^2) := by
  have h := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [hz.1, hz.2])
  simp [angularPower, stress, eta, Fintype.sum_sum_type,
    retarded, time, space]
  field_simp
  linear_combination 4 * q^2 * α^2 * h

/-- Larmor coefficient for a charge q. -/
def coefficient (q : ℝ) := 2 * q^2 / 3

/-- The rest-frame radiation power follows by integration of the
stress. At zero acceleration the integral vanishes for every R > 0. -/
theorem larmor (q α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ z in (-1 : ℝ)..1, angularPower q α R z) = coefficient q * α^2 := by
  let c := q^2 * α^2 / 2
  let P := fun z : ℝ => c * (z - z^3/3)
  have d (z : ℝ) : HasDerivAt P (c * (1-z^2)) z := by
    have h := hasDerivAt_id' z
    apply ((h.sub ((h.pow 3).div_const 3)).const_mul c).congr_deriv
    push_cast
    ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, c * (1-z^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact fun z hz => angular_flux q α hr hz
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => d z) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by dsimp [coefficient, P, c]; ring

/-- The axial first moment of the outgoing energy flux vanishes by the
same integration. The transverse first moments cancel by axial symmetry. -/
theorem axial_moment (q α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ z in (-1 : ℝ)..1, z * angularPower q α R z) = 0 := by
  let c := q^2 * α^2 / 2
  let P := fun z : ℝ => c * (z^2/2 - z^4/4)
  have d (z : ℝ) : HasDerivAt P (z * (c * (1-z^2))) z := by
    have h := hasDerivAt_id' z
    apply ((((h.pow 2).div_const 2).sub ((h.pow 4).div_const 4)).const_mul c).congr_deriv
    push_cast
    ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, z * (c * (1-z^2)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact fun z hz => congrArg (z * ·) (angular_flux q α hr hz)
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => d z) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by dsimp [P]; ring

/-- Minkowski pairing with the metric of `Fluid` and the convention
of `Charged.lorentz`. -/
def mink (u v : Form) := Charged.pair eta u v

private theorem split_mink (u v : Form) :
    mink u v = -(u time * v time) + ∑ i, u (space i) * v (space i) := by
  simp only [mink, Charged.pair, eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fintype.sum_sum_type, time, space]

private theorem mink_symm (u v : Form) : mink u v = mink v u := by
  simp only [split_mink, mul_comm]

private theorem dmink {u v : ℝ → Form} {a b : Form} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (a i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (b i) t) :
    HasDerivAt (fun s => mink (u s) (v s)) (mink a (v t) + mink (u t) b) t := by
  simp only [split_mink, add_add_add_comm (-(a time * v t time)) _ (-(u t time * b time)),
    ← neg_add, ← Finset.sum_add_distrib]
  exact ((hu time).mul (hv time)).neg.add
    (HasDerivAt.fun_sum fun i _ => (hu (space i)).mul (hv (space i)))

/-- Future-directed unit four-velocity and its proper-time derivative,
in a neighbourhood of the event. Inertial motion with u = rest and a = 0
is an example. -/
def ProperAt (u a : ℝ → Form) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, 0 < u s time ∧ mink (u s) (u s) = -1 ∧
    ∀ i, HasDerivAt (fun l => u l i) (a s i) s

variable {u a : ℝ → Form} {j : Form} {t : ℝ}

/-- Differentiating the proper-time constraint yields u·a = 0. -/
theorem acceleration_orthogonal (h : ProperAt u a t) : mink (u t) (a t) = 0 := by
  unfold ProperAt at h
  have du := h.self_of_nhds.2.2
  have hconst : HasDerivAt (fun s => mink (u s) (u s)) 0 t :=
    (hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq (h.mono fun _ hs => hs.2.1)
  have H := (dmink du du).unique hconst
  rw [mink_symm (a t)] at H
  linarith

/-- A second differentiation fixes the timelike projection of the
proper-time derivative j of the acceleration. -/
theorem jerk_projection (h : ProperAt u a t)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    mink (u t) j = -mink (a t) (a t) := by
  unfold ProperAt at h
  have hconst : HasDerivAt (fun s => mink (u s) (a s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (h.eventually_nhds.mono fun _ hs => acceleration_orthogonal hs)
  have H := (dmink h.self_of_nhds.2.2 hj).unique hconst
  linarith

private theorem norm_identity (h : ProperAt u a t) :
    u t time ^ 2 * mink (a t) (a t) = a t time ^ 2 +
      ∑ i : Fin 3, (u t time * a t (space i) - a t time * u t (space i)) ^ 2 := by
  have ho := acceleration_orthogonal h
  unfold ProperAt at h
  have hn := h.self_of_nhds.2.1
  simp only [split_mink, Fin.sum_univ_three] at ho hn ⊢
  linear_combination -(a t time ^ 2) * hn + 2 * u t time * a t time * ho

/-- The four-acceleration is spacelike or zero, even when its temporal
component is nonzero. -/
theorem acceleration_nonneg (h : ProperAt u a t) : 0 ≤ mink (a t) (a t) := by
  have he := norm_identity h
  unfold ProperAt at h
  apply nonneg_of_mul_nonneg_right _ (pow_pos h.self_of_nhds.1 2)
  rw [he]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Strict positivity of the proper acceleration squared away from
inertial events. -/
theorem acceleration_pos (h : ProperAt u a t) (ha : a t ≠ 0) : 0 < mink (a t) (a t) := by
  refine (acceleration_nonneg h).lt_of_ne fun he => ha ?_
  have hh := norm_identity h
  rw [← he, mul_zero] at hh
  have h0 : a t time = 0 := by
    have hsum : 0 ≤ ∑ i : Fin 3, (u t time * a t (space i) - a t time * u t (space i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  rw [split_mink, h0] at he
  have hv : ∀ i : Fin 3, a t (space i) = 0 := by
    simp only [Fin.sum_univ_three] at he
    intro i
    fin_cases i <;> norm_num at he ⊢ <;> nlinarith [
      sq_nonneg (a t (space 0)), sq_nonneg (a t (space 1)), sq_nonneg (a t (space 2))]
  funext i
  rcases i with i | i
  · rw [Subsingleton.elim i 0]
    exact h0
  · exact hv i

/-- Radiated energy per unit coordinate time equals the scalar rest
power, since the time component of κ(a·a)u is κ(a·a)dt/dτ. -/
def power (q : ℝ) (a : Form) := coefficient q * mink a a

/-- Covariant power agrees with the angular integral for the magnitude
of proper acceleration, and is independent of the radius. -/
theorem power_eq_integral (q : ℝ) (h : ProperAt u a t) {R : ℝ} (hr : 0 < R) :
    power q (a t) =
      ∫ z in (-1 : ℝ)..1, angularPower q (Real.sqrt (mink (a t) (a t))) R z := by
  rw [larmor _ _ hr, Real.sq_sqrt (acceleration_nonneg h)]
  rfl

/-- A nonzero charge radiates positive energy precisely when it has
nonzero four-acceleration. -/
theorem power_positive {q : ℝ} (hq : q ≠ 0) (h : ProperAt u a t) :
    0 < power q (a t) ↔ a t ≠ 0 := by
  refine ⟨fun hp hz => ?_, fun ha => mul_pos (by unfold coefficient; positivity)
    (acceleration_pos h ha)⟩
  simp [power, hz, split_mink] at hp

/-- Four-force from a prescribed electromagnetic field F. Raising the
first index of qFᵢⱼuʲ changes the sign of its temporal component. -/
def external (q : ℝ) (F : Tensor) (u : Form) (i : Idx) :=
  q * (if i = time then -force F u i else force F u i)

/-- Antisymmetry makes the external four-force orthogonal to u. -/
theorem external_orthogonal {F : Tensor} (hs : ∀ i j, F i j = -F j i)
    (q : ℝ) (v : Form) : mink v (external q F v) = 0 := by
  have h : (∑ i, v i * force F v i) = -(∑ i, v i * force F v i) := by
    simp only [force, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have hz : (∑ i, v i * force F v i) = 0 := by linarith
  calc
    _ = q * (∑ i, v i * force F v i) := by
      simp [external, split_mink, Fintype.sum_sum_type, time, space,
        Finset.mul_sum, mul_add, mul_left_comm]
    _ = 0 := by rw [hz, mul_zero]

/-- Mechanical plus bound four-momentum. χ is left free until the
proper-time and balance constraints determine it. -/
def dressed (m χ : ℝ) (v b : Form) (i : Idx) := m * v i - χ * b i

/-- Local four-momentum balance. Assume outgoing rate κ(a·a)u, with
zero net spatial momentum in the instantaneous rest frame and energy
given by the angular integral. The bound momentum is linear in acceleration. -/
def Balance (m q χ : ℝ) (F : Tensor) (u a : ℝ → Form) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => dressed m χ (u s) (a s) i)
    (external q F (u t) i - power q (a t) * u t i) t

/-- Local Lorentz–Abraham–Dirac reaction four-force. -/
def reaction (q : ℝ) (v b j : Form) (i : Idx) :=
  coefficient q * (j i - mink b b * v i)

/-- The reaction preserves the mass shell, including at inertial events. -/
theorem reaction_orthogonal (q : ℝ) (h : ProperAt u a t)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    mink (u t) (reaction q (u t) (a t) j) = 0 := by
  have hp := jerk_projection h hj
  unfold ProperAt at h
  calc
    _ = coefficient q * (mink (u t) j - mink (a t) (a t) * mink (u t) (u t)) := by
      simp only [split_mink, reaction, Fin.sum_univ_three]
      ring
    _ = 0 := by rw [hp, h.self_of_nhds.2.1]; ring

variable {m q χ : ℝ} {F : Tensor}

private theorem balance_iff (h : ProperAt u a t)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    Balance m q χ F u a t ↔
      (∀ i, external q F (u t) i = m * a t i - χ * j i + power q (a t) * u t i) := by
  unfold ProperAt at h
  have d (i : Idx) := ((h.self_of_nhds.2.2 i).const_mul m).sub ((hj i).const_mul χ)
  constructor
  · intro hb i
    exact (sub_eq_iff_eq_add.mp ((hb i).unique (d i)))
  · intro he i
    exact (d i).congr_deriv (by rw [he i]; ring)

/-- For κ = 2q²/3 the local balance law is equivalent to the full
third-order Lorentz–Abraham–Dirac equation, with no division by acceleration. -/
theorem lad_iff (h : ProperAt u a t) (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    Balance m q (coefficient q) F u a t ↔
      ∀ i, m * a t i = external q F (u t) i + reaction q (u t) (a t) j i := by
  rw [balance_iff h hj]
  apply forall_congr'
  intro i
  unfold power reaction
  constructor <;> intro he <;> linear_combination -he

/-- The coefficient of the bound term is fixed by four-momentum balance
and orthogonality at any event with nonzero acceleration. In particular,
there is no freedom to change this constant while retaining the same
radiation and the assumed linear bound momentum. -/
theorem coefficient_unique (hs : ∀ i j, F i j = -F j i) (h : ProperAt u a t)
    (ha : a t ≠ 0) (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t)
    (hb : Balance m q χ F u a t) : χ = coefficient q := by
  have he := (balance_iff h hj).mp hb
  have hp : mink (u t) (external q F (u t)) =
      m * mink (u t) (a t) - χ * mink (u t) j + power q (a t) * mink (u t) (u t) := by
    simp only [split_mink, Fin.sum_univ_three, he]
    ring
  rw [external_orthogonal hs, acceleration_orthogonal h, jerk_projection h hj, power] at hp
  apply mul_right_cancel₀ (acceleration_pos h ha).ne'
  unfold ProperAt at h
  rw [h.self_of_nhds.2.1] at hp
  linear_combination -hp

/-- Work of the electric field per unit proper time. Here uⁱ = γvⁱ. -/
def work (q : ℝ) (F : Tensor) (u : Form) := q * (e F ⬝ᵥ spatial u)

/-- Energy accounting for a varying external field. Work equals mechanical
energy gained, minus the change κΔa⁰, plus the outgoing radiation. If the
endpoints have equal temporal acceleration the bound contribution cancels.
Assume the local balance and integrability of the two power terms. -/
theorem energy_balance {F : ℝ → Tensor} {s t : ℝ}
    (h : ∀ l ∈ uIcc s t, (∀ i j, F l i j = -F l j i) ∧
      Balance m q (coefficient q) (F l) u a l)
    (hw : IntervalIntegrable (fun l => work q (F l) (u l)) volume s t)
    (hp : IntervalIntegrable (fun l => power q (a l) * u l time) volume s t) :
    (∫ l in s..t, work q (F l) (u l)) =
      m * (u t time - u s time) - coefficient q * (a t time - a s time) +
        ∫ l in s..t, power q (a l) * u l time := by
  have d : ∀ l ∈ uIcc s t, HasDerivAt (fun x => dressed m (coefficient q) (u x) (a x) time)
      (work q (F l) (u l) - power q (a l) * u l time) l := by
    intro l hl
    obtain ⟨hs, hb⟩ := h l hl
    apply (hb time).congr_deriv
    simp [work, external, Plasma.power hs]
  have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt d (hw.sub hp)
  rw [intervalIntegral.integral_sub hw hp, dressed, dressed] at HH
  linear_combination HH

end PhyslibElectromagnetism.Curved.RadiationReaction
