/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Escape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite affine endpoints

A finite parameter interval and an eventual derivative bound yield a
finite limit. A nonzero limiting velocity rules out arbitrarily late
returns to a fixed value. We use this twice at a critical horizon,
first for the radial momentum and then for the radius.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

variable {T c : ℝ} {r v : ℝ → ℝ}

/-- A uniform derivative bound near the finite upper end of an open
interval gives a finite limit. No derivative at the endpoint is used. -/
theorem finite_end (hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (v t) t)
    (hb : ∃ C, ∀ᶠ t in 𝓝[<] T, |v t| ≤ C) :
    ∃ b, Tendsto r (𝓝[<] T) (𝓝 b) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨a,ha,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hd.and hC)
  change a < T at ha
  have hx (x y : ℝ) (hx : a < x) (hy : y < T) (hxy : x ≤ y) :
      dist (r x) (r y) ≤ (|C|+1) * (y-x) := by
    rw [dist_comm, dist_eq_norm]
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := v)
      (fun z hz => (h (show z ∈ Ioo a T from
        ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩)).1.hasDerivWithinAt) ?_ _ (right_mem_Icc.mpr hxy)
    intro z hz
    rw [Real.norm_eq_abs]
    exact (h (show z ∈ Ioo a T from ⟨hx.trans_le hz.1, hz.2.trans hy⟩)).2.trans
      ((le_abs_self C).trans (by linarith))
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have hp : 0 < |C|+1 := by positivity
  let b := max a (T - ε / (|C|+1))
  have ht : b < T := max_lt ha (sub_lt_self _ (div_pos hε hp))
  have he (x y : ℝ) (hx' : x ∈ Ioo b T) (hy' : y ∈ Ioo b T) (he : x ≤ y) :
      dist (r x) (r y) < ε := by
    obtain ⟨hl,hr⟩ := max_lt_iff.mp hx'.1
    refine (hx x y hl hy'.2 he).trans_lt ?_
    rw [mul_comm, ← lt_div_iff₀ hp]
    linarith [hy'.2]
  refine ⟨r '' Ioo b T, image_mem_map (Ioo_mem_nhdsLT ht), ?_⟩
  rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy',rfl⟩
  rcases le_total x y with hxy | hyx
  · exact he x y hx' hy' hxy
  · rw [dist_comm]
    exact he y x hy' hx' hyx

/-- A finite limiting derivative is sufficient for continuation of a coordinate. -/
theorem limit_end (hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (v t) t)
    (hv : Tendsto v (𝓝[<] T) (𝓝 c)) : ∃ b, Tendsto r (𝓝[<] T) (𝓝 b) :=
  finite_end hd ⟨|c|+1, (hv.abs.eventually (gt_mem_nhds (by linarith : |c| < |c|+1))).mono
    fun _ ht => le_of_lt ht⟩

/-- A nonstationary tail can meet each level at most once. -/
theorem final_side (hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (v t) t)
    (hv : ∀ᶠ t in 𝓝[<] T, v t ≠ 0) (c : ℝ) : ∀ᶠ t in 𝓝[<] T, r t ≠ c := by
  obtain ⟨a,ha,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hd.and hv)
  by_cases he : ∃ x ∈ Ioo a T, r x = c
  · obtain ⟨x,hx,hc⟩ := he
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    intro he
    have ht (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt r (v z) z ∧ v z ≠ 0 :=
      h ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hy.1 (f := r)
      (fun z hz => (ht z hz).1.continuousAt.continuousWithinAt) (hc.trans he.symm)
    exact (ht z (Ioo_subset_Icc_self hz)).2
      ((ht z (Ioo_subset_Icc_self hz)).1.deriv.symm.trans hz')
  filter_upwards [Ioo_mem_nhdsLT (show a < T from ha)] with x hx
  exact fun he' => he ⟨x,hx,he'⟩

/-- Controlling a logarithmic derivative prevents vanishing or blow-up
of the coordinate magnitude in finite time. -/
theorem log_end {d : ℝ → ℝ} (hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt r (d t) t)
    (hn : ∀ᶠ t in 𝓝[<] T, r t ≠ 0) (hv : Tendsto (fun t => d t / r t) (𝓝[<] T) (𝓝 c)) :
    ∃ b, 0 < b ∧ Tendsto (fun t => |r t|) (𝓝[<] T) (𝓝 b) := by
  obtain ⟨l,hl⟩ := limit_end (r := fun t => Real.log (r t))
    ((hd.and hn).mono fun _ ht => ht.1.log ht.2) hv
  exact ⟨Real.exp l, Real.exp_pos _, (Real.continuous_exp.continuousAt.tendsto.comp hl).congr' (hn.mono fun _ ht => Real.exp_log_eq_abs ht)⟩

end PhyslibElectromagnetism.Curved.Kruskal
