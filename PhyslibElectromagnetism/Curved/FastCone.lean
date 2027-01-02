/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastEnergy
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating energy inequalities on causal cones

Pull a shrinking interval back to −1 ≤ u ≤ 1. Space derivatives of
the transformed flux incorporate exactly the two moving boundary
terms and their signs follow from the causal flux bound. The spatial
integration requires no decay assumptions at infinity.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

open MeasureTheory

variable {I : Set ℝ} {t x R T z C : ℝ} {f g : Profile}

/-- Slice of a continuous field. -/
theorem OnStrip.slice (h : OnStrip I f) (ht : t ∈ I) : Continuous (f t) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (h t ht x).comp (f := fun u => (t,u)) (continuousAt_const.prodMk continuousAt_id)

/-- Uniform bound on any compact rectangle contained in the strip. -/
theorem OnStrip.bound (h : OnStrip I f) {a b : ℝ} (hab : Icc a b ⊆ I) (l r : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, |f t x| ≤ K := by
  have hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc l r) :=
    fun p hp => (h p.1 (hab hp.1) p.2).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨K, fun s hs y hy => by simpa [Real.norm_eq_abs] using hK (s,y) ⟨hs, hy⟩⟩

private theorem differentiate (ho : IsOpen I) (hf : OnStrip I f) (hg : OnStrip I g)
    (h : ∀ s ∈ I, ∀ u, HasDerivAt (fun r => f r u) (g s u) s) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ u in (-1:ℝ)..1, f s u) (∫ u in (-1:ℝ)..1, g t u) t := by
  obtain ⟨a,b,ht',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  obtain ⟨l, hal, hlt⟩ := exists_between ht'.1
  obtain ⟨r, htr, hrb⟩ := exists_between ht'.2
  have hin : Icc l r ⊆ I := fun _ hs => hab ⟨hal.trans_le hs.1, hs.2.trans_lt hrb⟩
  have hn := Icc_mem_nhds hlt htr
  have hb : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨K, hk⟩ := hg.bound hin (-1) 1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => K) hn ?_
    ((hf.slice ht).intervalIntegrable _ _) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with s hs
    exact ((hf.slice (hin hs)).intervalIntegrable _ _).aestronglyMeasurable
  · exact ((hg.slice ht).intervalIntegrable _ _).aestronglyMeasurable
  · rw [uIoc_of_le hb]
    exact Eventually.of_forall fun u hu s hs => by
      simpa [Real.norm_eq_abs] using hk s hs u (Ioc_subset_Icc_self hu)
  · exact Eventually.of_forall fun u _ s hs => h s (hin hs) u

private def pos (z R t u : ℝ) := z + (R-t) * u

private def J (E : C1 I) (z R t u : ℝ) := (R-t) * E.val t (pos z R t u)

private def Jt (E : C1 I) (z R t u : ℝ) :=
  -E.val t (pos z R t u) + (R-t) *
    (E.dt t (pos z R t u) - u * E.dx t (pos z R t u))

private def H (E F : C1 I) (z R t u : ℝ) :=
  F.val t (pos z R t u) + u * E.val t (pos z R t u)

private def Hu (E F : C1 I) (z R t u : ℝ) :=
  (R-t) * F.dx t (pos z R t u) + E.val t (pos z R t u) +
    u * (R-t) * E.dx t (pos z R t u)

private theorem pull (h : OnStrip I f) (z R : ℝ) :
    OnStrip I (fun s u => f s (pos z R s u)) := by
  intro s hs u
  exact (h s hs (pos z R s u)).comp (x := (s,u)) (f := fun p : ℝ × ℝ => (p.1, pos z R p.1 p.2))
    (continuousAt_fst.prodMk (continuousAt_const.add
      ((continuousAt_const.sub continuousAt_fst).mul continuousAt_snd)))

private theorem rateJ (E : C1 I) (z R : ℝ) (ho : IsOpen I) (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ u in (-1:ℝ)..1, J E z R s u)
      (∫ u in (-1:ℝ)..1, Jt E z R t u) t := by
  have h₁ := pull E.cont z R
  have h₂ := pull E.time z R
  have h₃ := pull E.space z R
  refine differentiate ho
    (fun s hs u => (continuousAt_const.sub continuousAt_fst).mul (h₁ s hs u))
    (fun s hs u => (h₁ s hs u).neg.add ((continuousAt_const.sub continuousAt_fst).mul
      ((h₂ s hs u).sub (continuousAt_snd.mul (h₃ s hs u))))) ?_ ht
  intro s hs u
  have d := (hasDerivAt_id' s).const_sub R
  have dx := (d.mul_const u).const_add z
  have e := E.jet s hs (pos z R s u) (v := fun r => z+(R-r)*u)
    rfl rfl (hasDerivAt_id' s) dx
  convert d.fun_mul e using 1
  · rfl
  unfold Jt pos
  ring

private theorem rateH (E F : C1 I) (z R : ℝ) (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (H E F z R t) (Hu E F z R t u) u := by
  have dx := ((hasDerivAt_id' u).const_mul (R-t)).const_add z
  have e := E.jet t ht (pos z R t u) rfl rfl (hasDerivAt_const u t) dx
  have f := F.jet t ht (pos z R t u) rfl rfl (hasDerivAt_const u t) dx
  convert f.fun_add ((hasDerivAt_id' u).fun_mul e) using 1
  · rfl
  unfold Hu pos
  ring

private theorem growth (E F : C1 I) (ht : t ∈ I)
    (ht₀ : 0 ≤ t) (hR : t < R)
    (flux : ∀ x, |F.val t x| ≤ E.val t x)
    (prod : ∀ x ∈ Icc (z-R) (z+R), E.dt t x + F.dx t x ≤ C * E.val t x) :
    (∫ u in (-1:ℝ)..1, Jt E z R t u) ≤ C * (∫ u in (-1:ℝ)..1, J E z R t u) := by
  have h₁ := (pull E.cont z R).slice ht
  have h₂ := (pull E.time z R).slice ht
  have h₃ := (pull E.space z R).slice ht
  have h₄ := (pull F.space z R).slice ht
  have hj : Continuous (Jt E z R t) :=
    h₁.neg.add (continuous_const.mul (h₂.sub (continuous_id.mul h₃)))
  have hj' : Continuous (fun u => C * J E z R t u) :=
    continuous_const.mul (continuous_const.mul h₁)
  have hh : Continuous (Hu E F z R t) :=
    ((continuous_const.mul h₄).add h₁).add ((continuous_id.mul continuous_const).mul h₃)
  have hb : (-1:ℝ) ≤ 1 := by norm_num
  have hle : (∫ u in (-1:ℝ)..1, Jt E z R t u + Hu E F z R t u) ≤
      ∫ u in (-1:ℝ)..1, C * J E z R t u := by
    refine intervalIntegral.integral_mono_on hb ((hj.add hh).intervalIntegrable _ _)
      (hj'.intervalIntegrable _ _) ?_
    intro u hu
    have hpos : pos z R t u ∈ Icc (z-R) (z+R) := by
      unfold pos
      constructor
      · linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr hR.le)]
      · linarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hR.le)]
    unfold Jt Hu J
    linarith [mul_le_mul_of_nonneg_left (prod _ hpos) (sub_nonneg.mpr hR.le)]
  rw [intervalIntegral.integral_add (hj.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => rateH E F z R ht u)
      (hh.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hle
  unfold H at hle
  linarith [(abs_le.mp (flux (pos z R t 1))).1,
    (abs_le.mp (flux (pos z R t (-1)))).2]

/-- Local energy on the shrinking interval of radius R − t about z. -/
def localEnergy (E : C1 I) (z R t : ℝ) :=
  ∫ x in (z - (R-t))..(z + (R-t)), E.val t x

private theorem local_eq (E : C1 I) (z : ℝ) (hr : t < R) :
    localEnergy E z R t = ∫ u in (-1:ℝ)..1, J E z R t u := by
  unfold J pos localEnergy
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul _ (sub_pos.mpr hr).ne', smul_eq_mul,
    mul_inv_cancel_left₀ (sub_pos.mpr hr).ne', mul_neg_one, mul_one, sub_eq_add_neg z]

/-- Integrated causal energy estimate. The rate C is a pointwise
production bound on the compact rectangle, with no smallness assumption. -/
theorem cone (E F : C1 I) (ho : IsOpen I) (hi : Icc 0 T ⊆ I) (hT : 0 ≤ T) (hR : T < R)
    (flux : ∀ t ∈ Icc 0 T, ∀ x, |F.val t x| ≤ E.val t x)
    (prod : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (z-R) (z+R),
      E.dt t x + F.dx t x ≤ C * E.val t x) :
    localEnergy E z R T ≤ exp (C*T) * localEnergy E z R 0 := by
  let W := fun s => exp (-C*s) * (∫ u in (-1:ℝ)..1, J E z R s u)
  have dw (s) (hs : s ∈ Icc 0 T) := (((hasDerivAt_id' s).const_mul (-C)).exp).fun_mul
    (rateJ E z R ho (hi hs))
  have hm : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (dw s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dw s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hu := interior_subset hs
    have g := growth E F (hi hu) hu.1 (hu.2.trans_lt hR) (flux s hu) (prod s hu)
    unfold W
    rw [(dw s hu).deriv]
    linarith [mul_le_mul_of_nonneg_left g (exp_pos (-C*s)).le]
  have hh := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  unfold W at hh
  rw [neg_mul, exp_neg, mul_zero, exp_zero, one_mul, inv_mul_le_iff₀ (exp_pos _)] at hh
  rwa [local_eq E z hR, local_eq E z (hT.trans_lt hR)]


end PhyslibElectromagnetism.Curved.Fast
