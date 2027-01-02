/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CopsonCharge
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Schwarzschild electrostatic potential

A difference of two solutions with the same singular part should solve
the source-free equation throughout the exterior. We take this regularity
as a hypothesis. In z = cos θ we integrate the polar divergence by parts,
including both poles. The radial flux paired with the potential is
monotone. This yields uniqueness for matching boundary traces without
assuming separation into multipoles or any falloff of radial derivatives.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson

open Set Filter MeasureTheory
open scoped Topology

/-- Regular axisymmetric potential difference on the entire exterior.
Here p is r² times the radial derivative, u is the z derivative and d
is the angular divergence. Joint continuity up to the axis ensures the
angular integration by parts has no polar source terms. -/
structure Vacuum (M : ℝ) (w p u d : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn w.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  radialFlux : ContinuousOn p.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  polar : ContinuousOn u.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  divergence : ContinuousOn d.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  dr : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (fun t => w t z) (p r z / r^2) r
  dz : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (w r) (u r z) z
  flux : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1,
    HasDerivAt (fun y => (1-y^2) * r / (r-2*M) * u r y) (d r z) z
  gauss : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (fun t => p t z) (-d r z) r

/-- Integrated squared difference of potential on a sphere, divided by 2π. -/
def discrepancy (w : ℝ → ℝ → ℝ) (r : ℝ) := ∫ z in (-1 : ℝ)..1, w r z ^ 2

/-- The boundary term in the radial energy identity, divided by 2π. -/
def pairing (w p : ℝ → ℝ → ℝ) (r : ℝ) := ∫ z in (-1 : ℝ)..1, w r z * p r z

namespace Vacuum
variable {M r z : ℝ} {w p u d : ℝ → ℝ → ℝ}

private theorem bounds : (-1 : ℝ) ≤ 1 := by norm_num

private theorem slice {F : ℝ → ℝ → ℝ}
    (h : ContinuousOn F.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)) (hr : 2*M < r) :
    ContinuousOn (F r) (Icc (-1) 1) :=
  h.comp' (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hr, hz⟩)

private theorem differentiate {F G : ℝ → ℝ → ℝ}
    (h : ContinuousOn F.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1))
    (g : ContinuousOn G.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1))
    (e : ∀ t, 2*M < t → ∀ z ∈ Icc (-1) 1, HasDerivAt (fun s => F s z) (G t z) t)
    (hr : 2*M < r) :
    HasDerivAt (fun t => ∫ z in (-1 : ℝ)..1, F t z) (∫ z in (-1 : ℝ)..1, G r z) r := by
  obtain ⟨a, ha, har⟩ := exists_between hr
  have hn : Icc a (r+1) ∈ 𝓝 r := Icc_mem_nhds har (by linarith)
  obtain ⟨B, hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (g.mono (show Icc a (r+1) ×ˢ Icc (-1) 1 ⊆ _ from
      fun _ hx => ⟨ha.trans_le hx.1.1, hx.2⟩))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => B) hn ?_
    ((slice h hr).intervalIntegrable_of_Icc bounds) ?_ ?_ intervalIntegrable_const ?_).2
  · rw [uIoc_of_le bounds]
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact ((slice h ht).intervalIntegrable_of_Icc bounds).aestronglyMeasurable
  · rw [uIoc_of_le bounds]
    exact ((slice g hr).intervalIntegrable_of_Icc bounds).aestronglyMeasurable
  · rw [uIoc_of_le bounds]
    exact Eventually.of_forall fun z hz t ht => hb (t,z) ⟨ht, Ioc_subset_Icc_self hz⟩
  · rw [uIoc_of_le bounds]
    exact Eventually.of_forall fun z hz t ht => e t (ha.trans_le ht.1) z (Ioc_subset_Icc_self hz)

private theorem radius_sq (hM : 0 < M) :
    ContinuousOn (fun a : ℝ × ℝ => 1 / a.1 ^ 2) (Ioi (2*M) ×ˢ Icc (-1) 1) := by
  refine continuousOn_const.div (continuous_fst.continuousOn.pow 2) fun x hx => ?_
  exact (sq_pos_of_pos (show 0 < x.1 by linarith [show 2*M < x.1 from hx.1])).ne'

/-- The sign of the squared discrepancy's derivative is controlled by the pairing. -/
theorem discrepancy_deriv (h : Vacuum M w p u d) (hM : 0 < M) (hr : 2*M < r) :
    HasDerivAt (discrepancy w) ((2 * (1 / r^2)) * pairing w p r) r := by
  unfold discrepancy pairing
  rw [← intervalIntegral.integral_const_mul]
  refine differentiate (M := M) (F := fun t z => w t z ^ 2)
      (G := fun t z => (2 * (1 / t^2)) * (w t z * p t z))
      (by exact h.value.pow 2) ?_ ?_ hr
  · exact ((continuousOn_const (c := (2 : ℝ))).mul (radius_sq hM)).mul (h.value.mul h.radialFlux)
  intro t ht y hy
  apply ((h.dr t ht y hy).fun_pow 2).congr_deriv
  norm_num
  ring


private def angle (M r z : ℝ) (u : ℝ → ℝ → ℝ) := (1-z^2) * r / (r-2*M) * u r z

private theorem angular_part (h : Vacuum M w p u d) (hr : 2*M < r) :
    (∫ z in (-1 : ℝ)..1, u r z * angle M r z u + w r z * d r z) = 0 := by
  have hc : ContinuousOn (fun z => angle M r z u) (Icc (-1) 1) :=
    fun z hz => (h.flux r hr z hz).continuousAt.continuousWithinAt
  have hi := (((slice h.polar hr).mul hc).add
    ((slice h.value hr).mul (slice h.divergence hr))).intervalIntegrable_of_Icc
      (μ := volume) bounds
  have he : ∀ z ∈ uIcc (-1) 1, HasDerivAt (fun y => w r y * angle M r y u)
      (u r z * angle M r z u + w r z * d r z) z := by
    rw [uIcc_of_le bounds]
    exact fun z hz => (h.dz r hr z hz).mul (h.flux r hr z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hi]
  norm_num [angle]

/-- Green's identity on a sphere. Both radial and angular energies have
positive sign in the exterior. -/
theorem pairing_deriv (h : Vacuum M w p u d) (hM : 0 < M) (hr : 2*M < r) :
    HasDerivAt (pairing w p)
      (∫ z in (-1 : ℝ)..1, (1/r^2) * (p r z)^2 + (1-z^2) * r / (r-2*M) * (u r z)^2) r := by
  let G := fun (t z : ℝ) => (1/t^2) * (p t z)^2 - w t z * d t z
  have hg : ContinuousOn G.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1) :=
    ((radius_sq hM).mul (h.radialFlux.pow 2)).sub (h.value.mul h.divergence)
  have he : HasDerivAt (pairing w p) (∫ z in (-1 : ℝ)..1, G r z) r := by
    refine differentiate (M := M) (F := fun t z => w t z * p t z)
      (G := G) (h.value.mul h.radialFlux) hg ?_ hr
    intro t ht y hy
    apply ((h.dr t ht y hy).mul (h.gauss t ht y hy)).congr_deriv
    unfold G
    ring
  apply he.congr_deriv
  have hc : ContinuousOn (fun z => angle M r z u) (Icc (-1) 1) :=
    fun z hz => (h.flux r hr z hz).continuousAt.continuousWithinAt
  have hi := (((slice h.polar hr).mul hc).add
    ((slice h.value hr).mul (slice h.divergence hr))).intervalIntegrable_of_Icc
      (μ := volume) bounds
  rw [← add_zero (∫ z in (-1 : ℝ)..1, G r z), ← h.angular_part hr,
    ← intervalIntegral.integral_add (g := fun z => u r z * angle M r z u + w r z * d r z)
      ((slice hg hr).intervalIntegrable_of_Icc bounds) hi]
  apply intervalIntegral.integral_congr
  intro y _
  unfold G angle
  ring


/-- The integral of potential times radial flux is monotone outwards. -/
theorem pairing_mono (h : Vacuum M w p u d) (hM : 0 < M) :
    MonotoneOn (pairing w p) (Ioi (2*M)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ hr => (h.pairing_deriv hM hr).continuousAt.continuousWithinAt
  · exact fun _ hr =>
      (h.pairing_deriv hM (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 2*M < t := interior_subset ht
    rw [(h.pairing_deriv hM ht').deriv]
    apply intervalIntegral.integral_nonneg bounds
    intro y hy
    have hy' : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
    have ht0 : 0 < t := by linarith
    have ht2 := sub_pos.mpr ht'
    positivity

private theorem nonpositive (h : Vacuum M w p u d) (hM : 0 < M)
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) (hr : 2*M < r)
    (hs : 0 ≤ pairing w p r) : discrepancy w r ≤ 0 := by
  have hm : MonotoneOn (discrepancy w) (Ici r) := by
    have htr {t : ℝ} (ht : t ∈ Ici r) := hr.trans_le ht
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun _ ht => (h.discrepancy_deriv hM (htr ht)).continuousAt.continuousWithinAt
    · exact fun _ ht =>
        (h.discrepancy_deriv hM (htr (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(h.discrepancy_deriv hM (htr ht')).deriv]
      exact mul_nonneg (by positivity) (hs.trans (h.pairing_mono hM hr (htr ht') ht'))
  apply ge_of_tendsto hfar
  filter_upwards [eventually_ge_atTop r] with t ht
  exact hm le_rfl ht ht

/-- A regular source-free field with zero potential traces in angular L²
at the horizon and at infinity vanishes, including at both poles. -/
theorem dirichlet (h : Vacuum M w p u d) (hM : 0 < M)
    (hH : Tendsto (discrepancy w) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) (hr : 2*M < r) (hz : z ∈ Icc (-1) 1) :
    w r z = 0 := by
  by_contra hw
  have hp : 0 < discrepancy w r :=
    intervalIntegral.integral_pos (by norm_num) ((slice h.value hr).pow 2)
      (fun _ _ => sq_nonneg _) ⟨z, hz, sq_pos_of_ne_zero hw⟩
  apply hp.not_ge
  rcases le_total 0 (pairing w p r) with hs | hs
  · exact h.nonpositive hM hfar hr hs
  have hm : AntitoneOn (discrepancy w) (Ioc (2*M) r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun _ ht => (h.discrepancy_deriv hM ht.1).continuousAt.continuousWithinAt
    · exact fun _ ht =>
        (h.discrepancy_deriv hM (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(h.discrepancy_deriv hM ht'.1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((h.pairing_mono hM ht'.1 hr ht'.2).trans hs)
  apply ge_of_tendsto hH
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  exact hm ⟨ht.1, ht.2.le⟩ ⟨hr, le_rfl⟩ ht.2.le


private def total (F : ℝ → ℝ → ℝ) (r : ℝ) := ∫ z in (-1 : ℝ)..1, F r z

private theorem constant {F : ℝ → ℝ} {s : ℝ}
    (h : ∀ t, 2*M < t → HasDerivAt F 0 t) (hr : 2*M < r) (hs : 2*M < s) :
    F r = F s :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (2*M)).isPreconnected
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (h _ ht).deriv) hr hs

private theorem conserved (h : Vacuum M w p u d) {s : ℝ} (hr : 2*M < r) (hs : 2*M < s) :
    total p r = total p s := by
  refine constant (M := M) ?_ hr hs
  intro t ht
  have he := differentiate (M := M) (F := p) (G := fun t z => -(d t z))
    h.radialFlux h.divergence.neg h.gauss ht
  apply he.congr_deriv
  have hflux : ∀ z ∈ uIcc (-1) 1, HasDerivAt (fun y => angle M t y u) (d t z) z := by
    rw [uIcc_of_le bounds]
    exact h.flux t ht
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hflux
    ((slice h.divergence ht).intervalIntegrable_of_Icc bounds)]
  norm_num [angle]

private theorem constant_mode (h : Vacuum M w p u d) (hM : 0 < M) {s : ℝ}
    (hs : 2*M < s) (hq : total p s = 0) (hr : 2*M < r) : total w r = total w s := by
  refine constant (M := M) ?_ hr hs
  intro t ht
  have he := differentiate (M := M) (F := w) (G := fun t z => (1/t^2) * p t z)
    h.value (by exact (radius_sq hM).mul h.radialFlux)
    (by intro x hx y hy; apply (h.dr x hx y hy).congr_deriv; ring) ht
  apply he.congr_deriv
  rw [intervalIntegral.integral_const_mul]
  change (1/t^2) * total p t = 0
  rw [h.conserved ht hs, hq, mul_zero]

private theorem shift (h : Vacuum M w p u d) (hr : 2*M < r) (a : ℝ) :
    discrepancy (fun t z => w t z - a) r = discrepancy w r - 2*a*total w r + 2*a^2 := by
  have hc := slice h.value hr
  have hf : IntervalIntegrable (fun z => w r z ^ 2) volume (-1) 1 :=
    (hc.pow 2).intervalIntegrable_of_Icc bounds
  have hg : IntervalIntegrable (fun z => 2*a * w r z) volume (-1) 1 :=
    (continuousOn_const.mul hc).intervalIntegrable_of_Icc bounds
  have he : (fun z => (w r z - a)^2) = fun z => w r z ^ 2 - 2*a * w r z + a^2 := by
    funext z
    ring
  unfold discrepancy total
  rw [he, intervalIntegral.integral_add (hf.sub hg) intervalIntegrable_const,
    intervalIntegral.integral_sub hf hg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- A single sphere with zero net flux eliminates the free monopole.
The potential need only approach *some* constant at the horizon in
angular L², with its additive gauge fixed by decay at infinity. -/
theorem neutral (h : Vacuum M w p u d) (hM : 0 < M) {s a : ℝ}
    (hs : 2*M < s) (hq : (∫ z in (-1 : ℝ)..1, p s z) = 0)
    (hH : Tendsto (discrepancy (fun t y => w t y - a)) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) (hr : 2*M < r) (hz : z ∈ Icc (-1) 1) :
    w r z = 0 := by
  have hn (F : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ discrepancy F t :=
    intervalIntegral.integral_nonneg bounds (fun _ _ => sq_nonneg _)
  have hzero : total w s = 0 := by
    have hl : (total w s)^2 / 2 ≤ 0 := by
      apply ge_of_tendsto hfar
      filter_upwards [eventually_gt_atTop (2*M)] with t ht
      have he := hn (fun x y => w x y - total w s / 2) t
      rw [h.shift ht, h.constant_mode hM hs hq ht] at he
      linarith
    nlinarith [sq_nonneg (total w s)]
  refine h.dirichlet hM ?_ hfar hr hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH
    (Eventually.of_forall (hn w)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h.shift ht, h.constant_mode hM hs hq ht, hzero]
  nlinarith [sq_nonneg a]

end Vacuum
end PhyslibElectromagnetism.Curved.Copson
