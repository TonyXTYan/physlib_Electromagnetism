/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ElectrostaticUniqueness
public import PhyslibElectromagnetism.Curved.SmithWill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixing the regular field of a static charge

Take the singular part to be the original Copson potential, with c = 0.
The entire correction is a regular axisymmetric vacuum solution on
r > 2M, including at the source. It is allowed an arbitrary constant
horizon potential and vanishes at infinity, both in angular L².
No radial or multipole ansatz for that correction is necessary.
The neutral-hole condition on a single inner sphere fixes its value,
its radial field, and hence the regular force at coincidence.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson.Vacuum
open Set Filter MeasureTheory
open scoped Topology

variable {M b r z s a q : ℝ} {w p u d : ℝ → ℝ → ℝ}

private theorem bounds : (-1 : ℝ) ≤ 1 := by norm_num

private theorem remove (h : Vacuum M w p u d) (hM : 0 < M) (A : ℝ) :
    Vacuum M (fun t y => w t y - A/t) (fun t y => p t y + A) u d := by
  refine ⟨?_, ?_, h.polar, h.divergence, ?_, ?_, h.flux, ?_⟩
  · exact h.value.sub ((continuousOn_const (c := A)).div continuous_fst.continuousOn
      (fun x hx => show x.1 ≠ 0 by linarith [show 2*M < x.1 from hx.1]))
  · exact h.radialFlux.add (continuousOn_const (c := A))
  · intro t ht y hy
    apply ((h.dr t ht y hy).fun_sub ((hasDerivAt_const t A).fun_div
      (hasDerivAt_id' t) (by linarith))).congr_deriv
    ring
  · exact fun t ht y hy => (h.dz t ht y hy).sub_const (A/t)
  · exact fun t ht y hy => (h.gauss t ht y hy).add_const A

private theorem shift_limit (h : Vacuum M w p u d) {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ}
    (he : ∀ᶠ t in l, 2*M < t)
    (hw : Tendsto (discrepancy (fun t y => w t y - a)) l (𝓝 0))
    (hf : Tendsto f l (𝓝 c)) :
    Tendsto (discrepancy (fun t y => w t y - f t - (a-c))) l (𝓝 0) := by
  have hl := (hw.const_mul 2).add (((hf.sub_const c).pow 2).const_mul 4)
  norm_num at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact Eventually.of_forall fun _ => intervalIntegral.integral_nonneg bounds
      (fun _ _ => sq_nonneg _)
  filter_upwards [he] with t ht
  have hc : ContinuousOn (w t) (Icc (-1) 1) :=
    h.value.comp' (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨ht, hy⟩)
  have hi : IntervalIntegrable (fun y => (w t y - f t - (a-c))^2) volume (-1) 1 :=
    (((hc.sub continuousOn_const).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc bounds
  have hj : IntervalIntegrable (fun y => 2 * (w t y - a)^2) volume (-1) 1 :=
    (continuousOn_const.mul ((hc.sub continuousOn_const).pow 2)).intervalIntegrable_of_Icc bounds
  calc
    _ ≤ ∫ y in (-1 : ℝ)..1, 2 * (w t y - a)^2 + 2 * (f t - c)^2 := by
      apply intervalIntegral.integral_mono_on bounds hi (hj.add intervalIntegrable_const)
      intro y _
      nlinarith [sq_nonneg (w t y - a + (f t - c))]
    _ = _ := by
      rw [intervalIntegral.integral_add hj intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      unfold discrepancy
      ring

/-- Any regular static vacuum potential with constant horizon trace,
vanishing trace at infinity and flux −4πA in the gradient convention is
exactly A/r. The two traces are limits of angular mean squares. -/
theorem classify (h : Vacuum M w p u d) (hM : 0 < M) (hs : 2*M < s) (A : ℝ)
    (hp : (∫ y in (-1 : ℝ)..1, p s y) = -2*A)
    (hH : Tendsto (discrepancy (fun t y => w t y - a)) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) (hr : 2*M < r) (hz : z ∈ Icc (-1) 1) :
    w r z = A/r ∧ p r z = -A := by
  have h₁ := h.remove hM A
  have hi : ContinuousOn (p s) (Icc (-1) 1) :=
    h.radialFlux.comp' (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hs, hy⟩)
  have hq : (∫ y in (-1 : ℝ)..1, p s y + A) = 0 := by
    rw [intervalIntegral.integral_add (hi.intervalIntegrable_of_Icc bounds)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hp]
    ring
  have h₂ : Tendsto (fun t => A/t) (𝓝[>] (2*M)) (𝓝 (A/(2*M))) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds (by positivity)
  have h₃ : Tendsto (fun t => A/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₄ := h.shift_limit (l := 𝓝[>] (2*M)) self_mem_nhdsWithin hH h₂
  have h₅ := h.shift_limit (a := 0) (eventually_gt_atTop (2*M)) (by simpa using hfar) h₃
  simp only [sub_zero] at h₅
  have he (t : ℝ) (ht : 2*M < t) : w t z - A/t = 0 :=
    h₁.neutral hM hs hq h₄ h₅ ht hz
  refine ⟨sub_eq_zero.mp (he r hr), ?_⟩
  have hconst : HasDerivAt (fun t => w t z - A/t) 0 r := by
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht using he t ht
  have hder : (p r z + A) / r^2 = 0 := (h₁.dr r hr z hz).unique hconst
  have hn : r ≠ 0 := by linarith
  field_simp at hder
  linarith


/-- Existence in the regular class. The potential A/r solves the
exterior equation and has the required two traces. -/
theorem coulomb (hM : 0 < M) (A : ℝ) :
    Vacuum M (fun t _ => A/t) (fun _ _ => -A) (fun _ _ => 0) (fun _ _ => 0) ∧
    Tendsto (discrepancy (fun t _ => A/t - A/(2*M))) (𝓝[>] (2*M)) (𝓝 0) ∧
    Tendsto (discrepancy (fun t _ => A/t)) atTop (𝓝 0) := by
  have hzero : Vacuum M (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      ?_, ?_, ?_, ?_⟩ <;> intro t _ y _
    · simpa using hasDerivAt_const t (0:ℝ)
    · exact hasDerivAt_const y (0:ℝ)
    · simpa using hasDerivAt_const y (0:ℝ)
    · simpa using hasDerivAt_const t (0:ℝ)
  have hn : Tendsto (discrepancy (fun _ _ => 0)) atTop (𝓝 0) := by
    unfold discrepancy
    simp
  have hH : Tendsto (discrepancy (fun _ _ => 0)) (𝓝[>] (2*M)) (𝓝 0) := by
    unfold discrepancy
    simp
  have h₂ : Tendsto (fun t => -A/t) (𝓝[>] (2*M)) (𝓝 (-A/(2*M))) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds (by positivity)
  have h₃ : Tendsto (fun t => -A/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · simpa [neg_div] using hzero.remove hM (-A)
  · simpa [neg_div] using hzero.shift_limit (a := 0) (l := 𝓝[>] (2*M))
      self_mem_nhdsWithin (by simpa using hH) h₂
  · simpa [neg_div] using hzero.shift_limit (a := 0) (eventually_gt_atTop (2*M))
      (by simpa using hn) h₃

/-- Neutrality of one inner sphere determines the entire regular
correction to the bare Copson kernel. The correction need not have
been specified as a monopole. -/
theorem linet_unique (h : Vacuum M w p u d) (hM : 0 < M) (hs : 2*M < s) (hsb : s < b)
    (hc : enclosed M b q 0 s - (∫ y in (-1 : ℝ)..1, p s y) / 2 = 0)
    (hH : Tendsto (discrepancy (fun t y => w t y - a)) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) (hr : 2*M < r) (hz : z ∈ Icc (-1) 1) :
    w r z = q/b * M/r ∧ p r z = -(q/b * M) := by
  rw [inner q 0 hM (hs.trans hsb) hs hsb] at hc
  exact h.classify hM hs (q/b * M) (by linarith) hH hfar hr hz

/-- The regular force −q ∂ᵣw at the particle equals the symmetric
point-splitting limit. The measured force is fixed by the boundary
conditions on a general regular axisymmetric addition to Copson. -/
theorem regular_force (h : Vacuum M w p u d) (hM : 0 < M) (hs : 2*M < s) (hsb : s < b)
    (hc : enclosed M b q 0 s - (∫ y in (-1 : ℝ)..1, p s y) / 2 = 0)
    (hH : Tendsto (discrepancy (fun t y => w t y - a)) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0)) :
    -q * deriv (fun t => w t 1) b = q^2*M/b^3 ∧
    Tendsto (average M b q M) (𝓝[>] 0) (𝓝 (-q * deriv (fun t => w t 1) b)) := by
  have hb := hs.trans hsb
  have hz : (1 : ℝ) ∈ Icc (-1) 1 := ⟨bounds, le_rfl⟩
  have he : -q * deriv (fun t => w t 1) b = q^2*M/b^3 := by
    rw [(h.dr b hb 1 hz).deriv, (h.linet_unique hM hs hsb hc hH hfar hb hz).2]
    have hn : b ≠ 0 := by linarith
    field_simp
  rw [he]
  exact ⟨rfl, finite_part q M hM hb⟩

end PhyslibElectromagnetism.Curved.Copson.Vacuum
