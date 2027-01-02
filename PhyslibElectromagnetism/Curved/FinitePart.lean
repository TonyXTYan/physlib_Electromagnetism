/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.WorldTube
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite part of a retarded world-tube flux

Flat spacetime, Gaussian units, c = 1 and signature (−,+,+,+). Cut the
constant-retarded-distance tube of radius R with two future light cones
emitted at proper times t+RL and t+RU, with fixed dimensionless L < U.
Average the outward side flux over this proper-time interval, reverse its
sign for recoil, and add the Coulomb mass times the acceleration at t.
This is a particular subtraction and correlated shrinking prescription.
The two end caps are not included in the side flux.

The finite result depends on the midpoint displacement. We compute that
dependence before imposing orthogonality. The admissible midpoint will
allow both cuts to lie in the past of t, for example L = −2 and U = −2/3.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadiationReaction

open Set Filter MeasureTheory
open scoped Topology

/-- Recoil from side flux with a Coulomb mass subtraction. The denominator
is the proper-time separation of the cuts t+RL and t+RU. Use R > 0 and L < U. -/
def subtracted (q L U : ℝ) (u a : ℝ → Form) (t R : ℝ) (i : Idx) :=
  coulombMass q R * a t i -
    (∫ l in (t+R*L)..(t+R*U), tubeFlux q R (u l) (a l) i) / (R*(U-L))

/-- The candidate finite part with its dependence on the cut placement.
Here j is the proper-time derivative of a. -/
def finiteForce (q L U : ℝ) (v b j : Form) (i : Idx) :=
  -(q^2/2) * ((L+U)/2) * j i - power q b * v i

variable {L U t : ℝ} {u a : ℝ → Form} {j : Form}

private theorem local_interval {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ l < t, ∃ r > t, ∀ ⦃s⦄, s ∈ Icc l r → P s := by
  obtain ⟨ε, he, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at hh
  exact ⟨t-ε, sub_lt_self _ he, t+ε, lt_add_of_pos_right _ he, hh⟩

private theorem local_extension {f : ℝ → ℝ} (hc : ∀ᶠ x in 𝓝 t, ContinuousAt f x) :
    ∃ g, Continuous g ∧ f =ᶠ[𝓝 t] g := by
  obtain ⟨l, hl, r, hr, hh⟩ := local_interval hc
  let p := fun s : ℝ => max l (min s r)
  have hp : Continuous p := by unfold p; fun_prop
  refine ⟨fun x => f (p x), continuous_iff_continuousAt.mpr (fun x => ?_), ?_⟩
  · have he : p x ∈ Icc l r :=
      ⟨le_max_left _ _, max_le (hl.trans hr).le (min_le_right _ _)⟩
    exact (show ContinuousAt f (p x) from hh he).comp hp.continuousAt
  · filter_upwards [Icc_mem_nhds hl hr] with s hs
    simp only [p, min_eq_left hs.2, max_eq_right hs.1]

private theorem window_eventually (hLU : L < U) {P : ℝ → Prop}
    (h : ∀ᶠ s in 𝓝 t, P s) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ s ∈ uIcc L U, P (t+R*s) := by
  have hl : Tendsto (fun R : ℝ => t + R*L) (𝓝[>] 0) (𝓝 t) := by
    simpa using ((show Continuous (fun R : ℝ => t + R*L) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hu : Tendsto (fun R : ℝ => t + R*U) (𝓝[>] 0) (𝓝 t) := by
    simpa using ((show Continuous (fun R : ℝ => t + R*U) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨l, hlt, r, htr, hs⟩ := local_interval h
  filter_upwards [self_mem_nhdsWithin,
    hl.eventually (Icc_mem_nhds hlt htr), hu.eventually (Icc_mem_nhds hlt htr)] with R hR hL hU
  intro s hz
  rw [uIcc_of_le hLU.le] at hz
  apply hs
  have hR0 : 0 < R := hR
  exact ⟨hL.1.trans (by gcongr; exact hz.1), (show t+R*s ≤ t+R*U by gcongr; exact hz.2).trans hU.2⟩

private theorem rescale (f : ℝ → ℝ) (L U t : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ s in (t+R*L)..(t+R*U), f s) / (R*(U-L)) =
      (∫ s in L..U, f (t+R*s)) / (U-L) := by
  rw [intervalIntegral.integral_comp_add_mul f hr.ne' t, smul_eq_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mean_affine (A B : ℝ) (h : L < U) :
    (∫ s in L..U, A*s - B) / (U-L) = A*((L+U)/2) - B := by
  let F := fun s : ℝ => A*(s^2/2) - B*s
  have hd (s : ℝ) : HasDerivAt F (A*s-B) s := by
    have h' := hasDerivAt_id' s
    apply ((((h'.pow 2).div_const 2).const_mul A).sub (h'.const_mul B)).congr_deriv
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), div_eq_iff (sub_ne_zero.mpr h.ne')]
  dsimp [F]
  ring

private theorem window_rewrite (q : ℝ) (hLU : L < U) (i : Idx) (F G : ℝ → ℝ)
    (hF : Continuous F) (hG : Continuous G) {R : ℝ} (hR : 0 < R)
    (h : ∀ s ∈ uIcc L U, ProperAt u a (t+R*s) ∧
      dslope (fun l => a l i) t (t+R*s) = F (t+R*s) ∧
      power q (a (t+R*s)) * u (t+R*s) i = G (t+R*s)) :
    subtracted q L U u a t R i =
      (∫ s in L..U, -(q^2/2)*s*F (t+R*s) - G (t+R*s)) / (U-L) := by
  let H := fun s : ℝ => -(q^2/2)*s*F (t+R*s) - G (t+R*s)
  have hi : IntervalIntegrable H volume L U := Continuous.intervalIntegrable (by
    unfold H; fun_prop) _ _
  have he : (∫ s in L..U, tubeFlux q R (u (t+R*s)) (a (t+R*s)) i) =
      ∫ s in L..U, coulombMass q R * a t i - H s := by
    apply intervalIntegral.integral_congr
    intro s hs
    obtain ⟨hh, hf, hg⟩ := h s hs
    have hd := sub_smul_dslope (fun l => a l i) t (t+R*s)
    rw [smul_eq_mul, add_sub_cancel_left, hf] at hd
    dsimp only [H]
    rw [tube_flux q hR hh, hg, sub_eq_iff_eq_add.mp hd.symm]
    unfold coulombMass
    field_simp
    ring
  unfold subtracted
  rw [rescale (fun s => tubeFlux q R (u s) (a s) i) L U t hR, he,
    intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul]
  change _ = (∫ s in L..U, H s) / (U-L)
  generalize (∫ s in L..U, H s) = B
  field_simp [sub_ne_zero.mpr hLU.ne']
  ring

private theorem finite_part_component (q : ℝ) (hLU : L < U) (h : ProperAt u a t)
    (hc : ∀ᶠ s in 𝓝 t, ∀ i, ContinuousAt (fun l => a l i) s)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) (i : Idx) :
    Tendsto (fun R => subtracted q L U u a t R i) (𝓝[>] 0)
      (𝓝 (finiteForce q L U (u t) (a t) j i)) := by
  have hh : ∀ᶠ s in 𝓝 t, ProperAt u a s := by
    unfold ProperAt at *
    exact h.eventually_nhds
  have hd : ∀ᶠ s in 𝓝 t, ContinuousAt (dslope (fun l => a l i) t) s := by
    filter_upwards [hc] with s hs
    rcases eq_or_ne s t with rfl | hne
    · exact continuousAt_dslope_same.mpr (hj i).differentiableAt
    · exact (continuousAt_dslope_of_ne hne).mpr (hs i)
  have hp : ∀ᶠ s in 𝓝 t, ContinuousAt (fun l => power q (a l) * u l i) s := by
    unfold ProperAt at h
    filter_upwards [hc,h] with s hs hv
    have hu := (hv.2.2 i).continuousAt
    unfold power mink Charged.pair
    fun_prop
  obtain ⟨F,hF,eF⟩ := local_extension hd
  obtain ⟨G,hG,eG⟩ := local_extension hp
  have he := window_eventually hLU (hh.and (eF.and eG))
  let H := fun R s : ℝ => -(q^2/2)*s*F (t+R*s) - G (t+R*s)
  have hH : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have cc : Continuous (fun R => (∫ s in L..U, H R s)/(U-L)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := H) (μ := volume) hH L U).div_const _
  have h0 : (∫ s in L..U, H 0 s)/(U-L) = finiteForce q L U (u t) (a t) j i := by
    have ef : F t = j i := by rw [←eF.self_of_nhds, dslope_same, (hj i).deriv]
    simp only [H, zero_mul,add_zero,ef, ← eG.self_of_nhds]
    simp_rw [mul_right_comm (-(q^2/2)) _ (j i)]
    rw [mean_affine _ _ hLU, finiteForce]
    ring
  have Hlim := cc.tendsto 0
  rw [h0] at Hlim
  apply (Hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, he] with R hR hne
  exact (window_rewrite q hLU i F G hF hG hR hne).symm

/-- Limit of the mass-subtracted recoil as the tube radius tends to zero.
We require proper time and continuous acceleration near t, and the derivative
of acceleration at t. No bound momentum or self-force law is assumed. -/
theorem finite_part (q : ℝ) (hLU : L < U) (h : ProperAt u a t)
    (hc : ∀ᶠ s in 𝓝 t, ∀ i, ContinuousAt (fun l => a l i) s)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    Tendsto (subtracted q L U u a t) (𝓝[>] 0)
      (𝓝 (finiteForce q L U (u t) (a t) j)) :=
  tendsto_pi_nhds.mpr (finite_part_component q hLU h hc hj)

variable {q m : ℝ} {F : Tensor}

/-- The Coulomb energy removed by the prescription diverges for every
nonzero charge. -/
theorem coulomb_diverges (hq : q ≠ 0) :
    Tendsto (coulombMass q) (𝓝[>] 0) atTop := by
  have hq2 : 0 < q^2 / 2 := by positivity
  have h := tendsto_const_nhds.pos_mul_atTop hq2 tendsto_inv_nhdsGT_zero
  convert h using 1
  funext R
  rw [coulombMass, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem contract (v b j : Form) (c d : ℝ) :
    mink v (fun i => c * b i - d * j i) = c * mink v b - d * mink v j := by
  simp only [mink, Charged.pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The finite recoil contains a component parallel to the velocity
unless the midpoint displacement cancels the radiated power. -/
theorem finite_projection (q L U : ℝ) (h : ProperAt u a t)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    mink (u t) (finiteForce q L U (u t) (a t) j) =
      q^2 * mink (a t) (a t) * ((L+U)/4 + 2/3) := by
  unfold finiteForce
  rw [contract, jerk_projection h hj, power, coefficient]
  unfold ProperAt at h
  rw [h.self_of_nhds.2.1]
  ring

/-- At an accelerating event with nonzero charge, mass-shell compatibility
is equivalent to the indicated offset of the two cuts. This fixes their
midpoint, while leaving their separation arbitrary. -/
theorem orthogonal_iff (hq : q ≠ 0) (h : ProperAt u a t) (ha : a t ≠ 0)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    mink (u t) (finiteForce q L U (u t) (a t) j) = 0 ↔ L+U = -(8/3) := by
  rw [finite_projection _ _ _ h hj, mul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero _ hq) (acceleration_pos h ha).ne')]
  constructor
  · intro he
    linear_combination 4 * he
  · intro he
    linear_combination he / 4

/-- The compatible cut placement gives the Lorentz–Abraham–Dirac force,
including when the acceleration vanishes. -/
theorem finite_reaction (hcut : L+U = -(8/3)) (q : ℝ) (v b j : Form) :
    finiteForce q L U v b j = reaction q v b j := by
  funext i
  unfold finiteForce power reaction coefficient
  rw [hcut]
  ring

/-- The two cuts can both be strictly to the past of t. For instance
the interval [t−2R, t−2R/3] gives all components of the local reaction. -/
theorem past_cuts (q : ℝ) (h : ProperAt u a t)
    (hc : ∀ᶠ s in 𝓝 t, ∀ i, ContinuousAt (fun l => a l i) s)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    Tendsto (subtracted q (-2) (-(2/3)) u a t) (𝓝[>] 0)
      (𝓝 (reaction q (u t) (a t) j)) := by
  rw [← finite_reaction (L := -2) (U := -(2/3)) (by norm_num)]
  exact finite_part _ (by norm_num) h hc hj

/-- A finite equation of motion in terms of the actual shrinking-tube
limit. At a charged accelerating event it is equivalent to the compatible
midpoint and local dressed momentum balance. Thus the forward direction
does not assume a form or coefficient for the bound four-momentum. -/
theorem motion_iff (hLU : L < U) (hq : q ≠ 0) (hs : ∀ i k, F i k = -F k i)
    (h : ProperAt u a t) (ha : a t ≠ 0)
    (hc : ∀ᶠ s in 𝓝 t, ∀ i, ContinuousAt (fun l => a l i) s)
    (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    Tendsto (fun R i => external q F (u t) i + subtracted q L U u a t R i) (𝓝[>] 0)
      (𝓝 (fun i => m * a t i)) ↔
    L+U = -(8/3) ∧ Balance m q (coefficient q) F u a t := by
  have ht (i : Idx) := (finite_part_component q hLU h hc hj i).const_add
    (external q F (u t) i)
  rw [lad_iff h hj, tendsto_pi_nhds]
  constructor
  · intro hv
    have he (i : Idx) : m * a t i =
        external q F (u t) i + finiteForce q L U (u t) (a t) j i :=
      tendsto_nhds_unique (hv i) (ht i)
    have he' : finiteForce q L U (u t) (a t) j =
        fun i => m * a t i - 1 * external q F (u t) i := by
      funext i
      rw [he, one_mul, add_sub_cancel_left]
    have hcut : L+U = -(8/3) := by
      apply (orthogonal_iff hq h ha hj).mp
      rw [he', contract, acceleration_orthogonal h, external_orthogonal hs]
      ring
    refine ⟨hcut, fun i => ?_⟩
    rw [he, finite_reaction hcut]
  · rintro ⟨hcut, hm⟩ i
    have hi := ht i
    rw [finite_reaction hcut, ← hm i] at hi
    exact hi

end PhyslibElectromagnetism.Curved.RadiationReaction
