/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.BianchiDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Future isotropisation

The expansion-rate difference obeys a damped equation forced by the
magnetic stress. Frozen flux supplies an exact cancellation in the
weighted sum of squared shear and field strength. Its monotonicity
proves a quantitative inverse-volume bound and late-time decay of
both quantities relative to the expansion.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ a b t t₀ : ℝ} {f : ℝ → State} {x : State}

/-- Every positive transverse expansion rate and pair of positive
densities are compatible with expanding constrained data for either
sign of the field. The axial expansion is determined by the constraint. -/
theorem expanding_admissible {n U H : ℝ} (hn : 0 < n) (hU : 0 < U)
    (hH : 0 < H) (B : ℝ) :
    ∃ x ∈ expandingData, x 2 = H ∧ x 4 = n ∧ x 5 = U ∧ x 6 = B := by
  obtain ⟨x, hp, hc, hr, hl⟩ := admissible hn hU hH B
  refine ⟨x, ⟨hp, hc, ?_⟩, hr, hl⟩
  have hE : 0 < energy x := add_pos hp.2.2.1 hp.2.2.2
  have hR : 0 < x 2 := hr.symm ▸ hH
  suffices h : 0 < 2 * x 2 * theta x from pos_of_mul_pos_right h (by positivity)
  unfold constraint at hc
  unfold theta
  linarith [sq_nonneg (x 2), sq_nonneg (x 6), mul_pos Real.pi_pos hE]

/-- Squared difference of expansion rates plus three times the squared
magnetic field strength. It vanishes exactly for unmagnetised isotropic
expansion. -/
def anisotropy (x : State) := (x 2 - x 3) ^ 2 + 3 * x 6 ^ 2

/-- Positive fluid density separates the anisotropic contribution
from total squared expansion. -/
theorem theta_split (hc : constraint x = 0) :
    theta x ^ 2 = anisotropy x + 24 * Real.pi * energy x := by
  unfold constraint at hc
  unfold theta anisotropy
  linarith

/-- Magnetic forcing of the expansion-rate difference. -/
theorem shear_rate (h : Evolves γ f t) :
    HasDerivAt (fun s => f s 2 - f s 3)
      (-theta (f t) * (f t 2 - f t 3) + 2 * f t 6 ^ 2) t := by
  obtain ⟨_, _, hH, hK, _⟩ := evolves_iff.mp h
  convert hH.fun_sub hK using 1
  unfold dk dh theta
  ring

/-- Weighting the anisotropy by V^(4/3) cancels the magnetic terms
in the derivative. Only the shear term survives. -/
theorem dissipation (h : Evolves γ f t) (hp : Physical (f t)) :
    HasDerivAt (fun s => volume (f s) ^ (4/3:ℝ) * anisotropy (f s))
      (-(2/3:ℝ) * theta (f t) * volume (f t) ^ (4/3:ℝ) *
        (f t 2 - f t 3) ^ 2) t := by
  obtain ⟨_, _, _, _, _, _, hB⟩ := evolves_iff.mp h
  have hv := hp.volume_pos.ne'
  have hw := (volume_rate h).rpow_const (p := 4/3) (Or.inl hv)
  have hq := ((shear_rate h).pow 2).fun_add ((hB.pow 2).const_mul 3)
  convert hw.fun_mul hq using 1
  · rfl
  simp only [Pi.pow_apply]
  rw [Real.rpow_sub_one hv]
  unfold theta
  field_simp
  ring

/-- The weighted anisotropy is nonincreasing on every expanding solution.
The sign of the pressure plays no role in the cancellation. -/
theorem Solution.dissipates (h : Solution γ f a b) (h₀ : t₀ ∈ Ioo a b)
    (he : 0 < theta (f t₀)) :
    AntitoneOn (fun s => volume (f s) ^ (4/3:ℝ) * anisotropy (f s)) (Ioo a b) := by
  have hd (s) (hs : s ∈ Ioo a b) :=
    dissipation (((solution_iff hs).mp h).2.2 s hs) (h.positive s hs)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have hV := (h.positive s (interior_subset hs)).volume_pos
  have hθ := h.expanding h₀ he (interior_subset hs)
  rw [(hd s (interior_subset hs)).deriv]
  simp only [neg_mul]
  exact neg_nonpos.mpr (by positivity)

/-- Quantitative dilution of shear and magnetic energy per baryon. -/
theorem Future.dilution (F : Future γ t₀) (hx : x ∈ expandingData) (ht : t₀ ≤ t) :
    volume (F.run x t) * anisotropy (F.run x t) ≤
      volume x ^ (4/3:ℝ) * anisotropy x / volume (F.run x t) ^ (1/3:ℝ) := by
  obtain ⟨a, ha, h⟩ := F.solves x hx
  have hi : t₀ ∈ Ioo a (t+1) := ⟨ha, by linarith⟩
  have he : 0 < theta (F.run x t₀) := by rw [F.initial x hx]; exact hx.2.2
  have hs := (h (t+1) hi.2).dissipates hi he hi ⟨ha.trans_le ht, by linarith⟩ ht
  have hv := (F.invariant hx ht).1.volume_pos
  dsimp only at hs
  rw [F.initial x hx] at hs
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hv _)).mpr
  rw [show (4/3:ℝ) = 1 + 1/3 by norm_num, Real.rpow_add hv, Real.rpow_one] at hs
  rw [show (4/3:ℝ) = 1 + 1/3 by norm_num, mul_right_comm]
  exact hs

/-- The anisotropy decays faster than inverse volume. -/
theorem Future.anisotropy_zero (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => volume (F.run x s) * anisotropy (F.run x s)) atTop (𝓝 0) := by
  have hi := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (F.volume_infinite hγ hx)
  refine squeeze_zero' ?_ ((eventually_ge_atTop t₀).mono fun _ ht => F.dilution hx ht)
    (hi.const_div_atTop _)
  filter_upwards [eventually_ge_atTop t₀] with s hs
  have hp := (F.invariant hx hs).1.volume_pos
  unfold anisotropy
  positivity


/-- The anisotropy becomes negligible relative to squared expansion. -/
theorem Future.relative_zero (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => anisotropy (F.run x s) / theta (F.run x s) ^ 2) atTop (𝓝 0) := by
  let M := volume x * x 4
  have hM : 0 < M := mul_pos hx.1.volume_pos hx.1.2.2.1
  have hzero := (F.anisotropy_zero hγ hx).div_const M
  rw [zero_div] at hzero
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => by
    unfold anisotropy
    positivity)) ?_ hzero
  filter_upwards [eventually_ge_atTop t₀] with s hs
  obtain ⟨hp, hc, he⟩ := F.invariant hx hs
  have hle := (control hp hc he).2.2.2.1
  have hbound : M ≤ volume (F.run x s) * theta (F.run x s) ^ 2 := by
    unfold M
    rw [← (F.conserved hx hs).1]
    exact mul_le_mul_of_nonneg_left hle hp.volume_pos.le
  apply (div_le_div_iff₀ (sq_pos_of_pos he) hM).mpr
  rw [mul_assoc, mul_left_comm (volume _)]
  exact mul_le_mul_of_nonneg_left hbound (by unfold anisotropy; positivity)

private theorem relative_small (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData)
    (q : State → ℝ) (hq : ∀ y, q y ^ 2 ≤ anisotropy y) :
    Tendsto (fun s => q (F.run x s) / theta (F.run x s)) atTop (𝓝 0) := by
  have hg := (Real.continuous_sqrt.tendsto 0).comp (F.relative_zero hγ hx)
  rw [Real.sqrt_zero] at hg
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall ?_) hg
  intro s
  dsimp only [Function.comp_apply]
  rw [← Real.sqrt_sq_eq_abs, div_pow]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hq _) (sq_nonneg _))

/-- Signed magnetic strength becomes negligible relative to expansion. -/
theorem Future.field_zero (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => F.run x s 6 / theta (F.run x s)) atTop (𝓝 0) :=
  relative_small F hγ hx (fun y => y 6) fun y => by
    unfold anisotropy
    linarith [sq_nonneg (y 2 - y 3), sq_nonneg (y 6)]

/-- Both Hubble rates approach one third of the total expansion in
relative terms, even for large initial anisotropy and signed field. -/
theorem Future.isotropises (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => F.run x s 2 / theta (F.run x s)) atTop (𝓝 (1/3)) ∧
    Tendsto (fun s => F.run x s 3 / theta (F.run x s)) atTop (𝓝 (1/3)) := by
  have hr := relative_small F hγ hx (fun y => y 2 - y 3) fun y => by
    unfold anisotropy
    exact le_add_of_nonneg_right (by positivity)
  constructor
  · have h := (hr.add_const 1).div_const 3
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop t₀] with s hs
    have he := (F.invariant hx hs).2.2
    field_simp
    unfold theta
    ring
  · have h := ((hr.const_mul (-2)).add_const 1).div_const 3
    rw [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop t₀] with s hs
    have he := (F.invariant hx hs).2.2
    field_simp
    unfold theta
    ring


private theorem thermal_limit (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => volume (F.run x s) * F.run x s 5) atTop
      (𝓝 (if γ = 1 then volume x * x 5 else 0)) := by
  have had (s) (hs : t₀ ≤ s) :
      F.run x s 5 * volume (F.run x s)^γ = x 5 * volume x^γ := by
    obtain ⟨a, ha, h⟩ := F.solves x hx
    have hi : t₀ ∈ Ioo a (s+1) := ⟨ha, by linarith⟩
    have hsol := h (s+1) hi.2
    have he := adiabatic ((solution_iff hi).mp hsol).2.2
      (fun _ hu => (hsol.positive _ hu).volume_pos.ne') hi
      (show s ∈ Ioo a (s+1) from ⟨ha.trans_le hs, by linarith⟩)
    rwa [F.initial x hx] at he
  rcases hγ.eq_or_lt with h | h
  · subst γ
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t₀] with s hs
    simpa only [Real.rpow_one, mul_comm] using (had s hs).symm
  · rw [ite_eq_right h.ne']
    have hi := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (F.volume_infinite hγ hx)
    apply (hi.const_div_atTop (x 5 * volume x ^ γ)).congr'
    filter_upwards [eventually_ge_atTop t₀] with s hs
    have hv := (F.invariant hx hs).1.volume_pos
    have hpow := Real.rpow_pos_of_pos hv γ
    dsimp only [Function.comp_apply]
    rw [← had s hs, Real.rpow_sub_one hv.ne']
    field_simp

/-- The limit of Vθ² is 24π times the conserved rest mass per coordinate
cell. For pressureless gas (γ = 1) the internal energy per cell also
persists, so its initial value enters this mass. -/
theorem Future.expansion_limit (F : Future γ t₀) (hγ : 1 ≤ γ) (hx : x ∈ expandingData) :
    Tendsto (fun s => volume (F.run x s) * theta (F.run x s) ^ 2) atTop
      (𝓝 (24 * Real.pi * (volume x * x 4 + if γ = 1 then volume x * x 5 else 0))) := by
  have hE := (thermal_limit F hγ hx).const_add (volume x * x 4)
  have h := (F.anisotropy_zero hγ hx).add (hE.const_mul (24 * Real.pi))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop t₀] with s hs
  rw [theta_split (F.invariant hx hs).2.1, ← (F.conserved hx hs).1]
  unfold energy
  ring


end PhyslibElectromagnetism.Curved.Bianchi
