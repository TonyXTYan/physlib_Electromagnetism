/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.ShellTransport
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Superradiant amplification at infinity

Use the two transverse components of F and Σ F raised. The
incoming and outgoing combinations reduce in a flat end to
the characteristic sums and differences of the transverse
fields. Their squared difference gives the exact stationary
power even before taking the limit. It is sufficient to have L²
limits of the angular amplitude envelopes, since the phase need
not converge. Existence of modes with such limits is separate.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Superradiance
open SpaceTime Set Filter Rotating
open Ingoing (frame sum4)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h ω : ℝ} {m : ℤ} {F G : SpaceTime 3 → Tensor} {x : SpaceTime 3}

open MeasureTheory

variable {t ψ r u : ℝ}

/-- The half sums and half differences for one quadrature, with
the angular coframe factors appropriate to u = cos θ. Here s is
+1 for inward and −1 for outward propagation. -/
def portPower (M a Q : ℝ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (s : ℝ) :=
  let z := Real.sqrt (1 - x U₂ ^ 2)
  ((z * F x V₀ U₂ + s * density M a Q F x R₁ U₂ / z) / 2)^2 +
    ((F x V₀ P₃ / z + s * z * density M a Q F x R₁ P₃) / 2)^2

/-- The displacement between the two positive densities is the
inward stationary Killing flux at every finite radius. -/
theorem portPower_sub (M a Q : ℝ) (hs : ∀ i j, F x i j = -F x j i)
    (hy : 0 < 1 - x U₂ ^ 2) :
    portPower M a Q F x 1 - portPower M a Q F x (-1) = radial M a Q F x V₀ := by
  have hz := (Real.sqrt_pos.mpr hy).ne'
  have e := flux_row M a Q hs 0
  simp only [zero_mul,add_zero,sub_zero] at e
  rw [e]
  unfold portPower
  dsimp only
  field_simp
  ring

/-- Angular amplitude envelope of the two quadratures. -/
def envelope (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ s r u : ℝ) :=
  Real.sqrt (portPower M a Q F (sectionLine t r ψ u) s +
    portPower M a Q G (sectionLine t r ψ u) s)

/-- Energy balance of the incident and scattered envelopes. -/
theorem envelope_sub (q : Helical M a Q ω m F G (sectionLine t r ψ u))
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    envelope M a Q F G t ψ 1 r u ^ 2 - envelope M a Q F G t ψ (-1) r u ^ 2 =
      average M a Q F G V₀ (sectionLine t r ψ u) := by
  have hy : 0 < 1 - sectionLine t r ψ u U₂ ^ 2 := by
    rw [section_latitude]
    nlinarith [hu.1,hu.2]
  have e (P : SpaceTime 3 → Tensor) (s : ℝ) :
      0 ≤ portPower M a Q P (sectionLine t r ψ u) s := by
    unfold portPower
    dsimp only
    positivity
  unfold envelope average
  rw [Real.sq_sqrt (add_nonneg (e _ _) (e _ _)),Real.sq_sqrt (add_nonneg (e _ _) (e _ _))]
  linear_combination portPower_sub M a Q (q.1.skew _) hy + portPower_sub M a Q (q.2.skew _) hy

/-- Finite total angular power per unit azimuth. -/
abbrev EnvelopeSpace := Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))

/-- An L² trace at infinity of the actual field envelope, with no
phase choice or assumed relation between the two ends. -/
def FarTrace (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ s : ℝ) (A : EnvelopeSpace) :=
  ∃ f : ℝ → EnvelopeSpace, Tendsto f atTop (𝓝 A) ∧
    ∀ᶠ r in atTop, ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      f r u = envelope M a Q F G t ψ s r u

private theorem power (A : EnvelopeSpace) :
    (∫ u in Ioo (-1 : ℝ) 1, A u ^ 2) = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [pow_two]

variable {A B : EnvelopeSpace}

/-- The horizon flux is exactly the power difference of the
asymptotic incident and scattered traces. -/
theorem far_balance (shells : ∀ R : ℝ, h < R → Shell M a Q ω m F G t ψ h R)
    (hi : FarTrace M a Q F G t ψ 1 A) (ho : FarTrace M a Q F G t ψ (-1) B) :
    ‖A‖^2 - ‖B‖^2 = integrated M a Q t h ψ F G V₀ := by
  obtain ⟨f,hf,ef⟩ := hi
  obtain ⟨g,hg,eg⟩ := ho
  apply tendsto_nhds_unique ((hf.norm.pow 2).sub (hg.norm.pow 2))
  apply tendsto_const_nhds.congr'
  filter_upwards [ef,eg,eventually_gt_atTop h] with r hfr hgr hr
  change integrated M a Q t h ψ F G V₀ = ‖f r‖^2 - ‖g r‖^2
  rw [← (shells r hr).conservation,← power,← power,
    ← integral_sub (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq, integrated,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply integral_congr_ae
  filter_upwards [hfr,hgr,ae_restrict_mem measurableSet_Ioo] with u hu hv hm
  rw [hu,hv]
  have hr' : r < r + 1 := by linarith
  exact (envelope_sub ((shells (r+1) (hr.trans hr')).mode r ⟨hr,hr'⟩ u hm) hm).symm

/-- Amplification at infinity is equivalent to the superradiant
frequency band, given a regular transmitted helical Maxwell mode
and the two far traces. No flux balance is postulated. -/
theorem far_amplification_iff (shells : ∀ R : ℝ, h < R → Shell M a Q ω m F G t ψ h R)
    (hi : FarTrace M a Q F G t ψ 1 A) (ho : FarTrace M a Q F G t ψ (-1) B)
    (q : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (hw : 0 < ω)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hf : transverse M a Q t h ψ F G u ≠ 0) :
    ‖A‖^2 < ‖B‖^2 ↔ ω < m * spin a h :=
  q.amplification_iff H hw hu hf (far_balance shells hi ho)


end PhyslibElectromagnetism.Curved.Superradiance
