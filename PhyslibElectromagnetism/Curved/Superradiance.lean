/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.HelicalBalance

/-!
# The electromagnetic superradiance condition

We derive (ω − m Ω) E = ω C on a rotating horizon, with E the
inward stationary Killing energy and C the generator energy. The
latter is nonnegative and strictly positive if either transverse
field is excited at a single interior latitude. Thus superradiance
depends on the sign of the detuning. The final exterior amplification
test takes flux conservation between the horizon and exterior ports
as a separate hypothesis.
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

variable {t ψ : ℝ}

/-- The integrated flux of the horizon generator. -/
def corotating (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) : ℝ :=
  integrated M a Q t h ψ F G V₀ + spin a h * integrated M a Q t h ψ F G P₃

/-- Its angular density for the two real quadratures. -/
def transverse (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) (u : ℝ) : ℝ :=
  average M a Q F G V₀ (sectionLine t h ψ u) +
    spin a h * average M a Q F G P₃ (sectionLine t h ψ u)

/-- The total density equals the sum of the two generator fluxes. -/
theorem transverse_eq (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) (u : ℝ) :
    transverse M a Q t h ψ F G u =
      generatorFlux M a Q h F (sectionLine t h ψ u) +
        generatorFlux M a Q h G (sectionLine t h ψ u) := by
  unfold transverse average generatorFlux
  ring

/-- Nonnegativity holds separately at every regular latitude. -/
theorem RegularMode.transverse_nonneg (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ transverse M a Q t h ψ F G u := by
  have hy : 0 < 1 - sectionLine t h ψ u U₂ ^ 2 := by
    rw [section_latitude]
    nlinarith [hu.1,hu.2]
  rw [transverse_eq]
  exact add_nonneg (generator_nonneg H (section_radius _ _ _ _) hy ((p.mode u hu).1.skew _))
    (generator_nonneg H (section_radius _ _ _ _) hy ((p.mode u hu).2.skew _))

private theorem radial_continuous (M Q : ℝ) (hx : Ingoing.regular a x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) (j : Idx) :
    ContinuousAt (fun y => radial M a Q F y j) x := by
  have hd := density_diff M Q hx hf
  apply DifferentiableAt.continuousAt (𝕜 := ℝ)
  unfold radial mixed
  apply DifferentiableAt.sub
  · exact DifferentiableAt.fun_sum fun k _ => (hd R₁ k).mul (hf j k)
  split_ifs
  · simp only [div_eq_inv_mul]
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ =>
      (hd i k).mul (hf i k)
  exact differentiableAt_const _

private theorem transverse_continuous (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (transverse M a Q t h ψ F G) u := by
  have hx : Ingoing.regular a (sectionLine t h ψ u) := by
    refine ⟨(scale_pos H (section_radius _ _ _ _)).ne',?_⟩
    rw [section_latitude]
    nlinarith [hu.1,hu.2]
  have dl : ContinuousAt (sectionLine t h ψ) u := by unfold sectionLine; fun_prop
  have df := radial_continuous M Q hx (p.mode u hu).1.diff
  have dg := radial_continuous M Q hx (p.mode u hu).2.diff
  exact ((df V₀).add (dg V₀) |>.add (continuousAt_const.mul ((df P₃).add (dg P₃)))).comp dl

/-- The open latitude interval suffices even when the coordinates
themselves have no continuous extension to the poles. -/
theorem RegularMode.corotating_eq (p : RegularMode M a Q ω m F G t h ψ) :
    corotating M a Q t h ψ F G =
      ∫ u in Ioo (-1 : ℝ) 1, transverse M a Q t h ψ F G u := by
  unfold corotating integrated
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add p.energy (p.angular.const_mul _),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

/-- The horizon cannot supply positive outward generator energy. -/
theorem RegularMode.corotating_nonneg (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) : 0 ≤ corotating M a Q t h ψ F G := by
  rw [p.corotating_eq]
  exact setIntegral_nonneg measurableSet_Ioo (p.transverse_nonneg H)

/-- If either quadrature has nonzero generator flux anywhere on
the open section, the integrated flux is strictly positive. -/
theorem RegularMode.corotating_pos (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1)
    (hf : transverse M a Q t h ψ F G u ≠ 0) :
    0 < corotating M a Q t h ψ F G := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] transverse M a Q t h ψ F G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact p.transverse_nonneg H y hy
  have hi : IntegrableOn (transverse M a Q t h ψ F G) (Ioo (-1 : ℝ) 1) :=
    (p.energy.add (p.angular.const_mul (spin a h))).1.congr_set_ae Ioo_ae_eq_Ioc
  rw [p.corotating_eq, setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  apply Measure.measure_pos_of_mem_nhds volume (x := u)
  exact inter_mem ((transverse_continuous p H u hu).eventually_ne hf) (Ioo_mem_nhds hu.1 hu.2)

/-- Exact energy identity including zero frequency and synchronous
modes. No division by the detuning is required. -/
theorem RegularMode.detuning (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) :
    (ω - m * spin a h) * integrated M a Q t h ψ F G V₀ =
      ω * corotating M a Q t h ψ F G := by
  unfold corotating
  linear_combination -spin a h * p.ratio H

/-- A positive-frequency transmitted mode has negative inward
stationary energy exactly below the corotation threshold. -/
theorem RegularMode.extraction_iff (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (hw : 0 < ω)
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hf : transverse M a Q t h ψ F G u ≠ 0) :
    integrated M a Q t h ψ F G V₀ < 0 ↔ ω < m * spin a h := by
  have hp := mul_pos hw (p.corotating_pos H hu hf)
  rw [← p.detuning H] at hp
  rcases mul_pos_iff.mp hp with hpos | hneg
  · exact iff_of_false (not_lt.mpr hpos.2.le) (not_lt.mpr (sub_pos.mp hpos.1).le)
  · exact iff_of_true hneg.2 (sub_neg.mp hneg.1)

/-- For exterior ports carrying the same net stationary power as
the horizon, this is precisely the criterion for amplification. -/
theorem RegularMode.amplification_iff (p : RegularMode M a Q ω m F G t h ψ)
    (H : Horizon M a Q h) (hw : 0 < ω)
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hf : transverse M a Q t h ψ F G u ≠ 0)
    {incoming outgoing : ℝ} (net : incoming - outgoing = integrated M a Q t h ψ F G V₀) :
    incoming < outgoing ↔ ω < m * spin a h := by
  rw [← p.extraction_iff H hw hu hf,← net,sub_neg]


end PhyslibElectromagnetism.Curved.Superradiance
