/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastUniqueness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sharp obstruction at first characteristic crossing

The cone uniqueness theorem forces the right invariant of every
classical competitor to retain its initial value along the simple
rays up to the crossing time. Continuity extends this identity to
the crossing, where differentiability in the ray label contradicts
the vanishing Jacobian. A smooth nonvacuum example breaks at t = 1.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

variable {I J : Set ℝ} {L : Law} {T ξ : ℝ}

/-- Restrict time while preserving the underlying functions. -/
def C1.restrict (f : C1 I) (h : J ⊆ I) : C1 J where
  val := f.val
  dt := f.dt
  dx := f.dx
  cont t ht := f.cont t (h ht)
  time t ht := f.time t (h ht)
  space t ht := f.space t (h ht)
  jet t ht := f.jet t (h ht)

/-- Classical solutions restrict to any smaller time set. -/
def Classical.restrict (F : Classical L I) (h : J ⊆ I) : Classical L J where
  R := F.R.restrict h
  S := F.S.restrict h
  ordered := F.ordered
  physical t ht := F.physical t (h ht)

namespace Data

/-- No classical solution with these initial data can include a positive
time T when the ray Jacobian first vanishes at ξ. Regularity is only
assumed on the preceding open strip J. -/
theorem breaking (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (hT : 0 < T) (hJ : IsOpen J) (hi : Ico 0 T ⊆ J)
    (reg : ∀ t ∈ J, ∃ δ, Regular D.V t δ)
    (zero : jac D.V T ξ = 0) (inc : J ⊆ I) (last : T ∈ I) :
    ¬∃ G : Classical L I, ∀ x, G.R.val 0 x = D.R x ∧ G.S.val 0 x = D.S := by
  rintro ⟨G, hG⟩
  let F := D.classical L h reg
  have h₀ (x : ℝ) :
      F.R.val 0 x = (G.restrict inc).R.val 0 x ∧ F.S.val 0 x = (G.restrict inc).S.val 0 x := by
    have he : foot D.V 0 x = x := by simpa [ray] using D.causal.hit 0 x
    exact ⟨(congrArg D.R he).trans (hG x).1.symm, (hG x).2.symm⟩
  have eq (u) : G.R.val T (ray D.V T u) = D.R u := by
    have hc : ContinuousAt (fun t => G.R.val t (ray D.V t u)) T :=
      (G.R.cont T last (ray D.V T u)).comp (f := fun t => (t, ray D.V t u))
        (continuousAt_id.prodMk (continuousAt_const.add
          (continuousAt_id.mul continuousAt_const)))
    refine tendsto_nhds_unique
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio T) hc.tendsto) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    have hsub : Icc 0 t ⊆ J := fun _ hs => hi ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hh := (F.unique (G.restrict inc) hJ hsub ht.1 h₀ (ray D.V t u)).1
    obtain ⟨_, hr⟩ := reg t (hi ht)
    exact (congrArg D.R (D.causal.back hr u)).symm.trans hh
  have dg := (Jet.space (G.R.jet T last (ray D.V T ξ))).comp ξ (D.causal.rate T ξ)
  have hag : G.R.val T ∘ ray D.V T = D.R := funext eq
  rw [hag, zero, mul_zero] at dg
  have hz := dg.deriv
  rw [jac, (D.gradient ξ).deriv, hz, mul_zero, mul_zero, add_zero] at zero
  exact one_ne_zero zero

/-- A smooth compression wave bounded away from vacuum. -/
def compression : Data where
  R x := 1 - 4/3 * tanh x
  S := -3
  diff x := (((tanh_rate x).const_mul (4/3)).const_sub 1).differentiableAt
  gap x := by linarith [tanh_lt_one x]

/-- Smoothness of the concrete compression data. -/
theorem compression_smooth : ContDiff ℝ 1 compression.R := by
  have ht : ContDiff ℝ 1 tanh := by
    rw [show tanh = (fun x => sinh x / cosh x) by funext x; exact tanh_eq_sinh_div_cosh x]
    exact contDiff_id.sinh.div contDiff_id.cosh (fun x => (cosh_pos x).ne')
  exact contDiff_const.sub (contDiff_const.mul ht)

private theorem velocity_deriv (x : ℝ) : _root_.deriv compression.V x =
    -(1 / (cosh ((3 * compression.R x + compression.S)/4)^2 * cosh x ^ 2)) := by
  have hd : HasDerivAt compression.R (-(4/3 * (1 / cosh x^2))) x :=
    ((tanh_rate x).const_mul (4/3)).const_sub 1
  rw [(compression.gradient x).deriv, hd.deriv]
  ring

/-- The entire open unit time interval is free of crossing. -/
theorem compression_regular (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    ∃ δ, Regular compression.V t δ := by
  refine ⟨1-|t|, sub_pos.mpr (abs_lt.mpr ht), fun ξ => ?_⟩
  have hh : |_root_.deriv compression.V ξ| ≤ 1 := by
    rw [velocity_deriv, abs_neg]
    have ha := one_le_cosh ((3 * compression.R ξ + compression.S)/4)
    have hb := one_le_cosh ξ
    have hq : 1 ≤ cosh ((3 * compression.R ξ + compression.S)/4)^2 * cosh ξ ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
    rw [abs_of_pos (one_div_pos.mpr (by linarith)), div_le_iff₀ (by linarith), one_mul]
    exact hq
  have hv : |t * _root_.deriv compression.V ξ| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hh
  unfold jac
  linarith [(abs_le.mp hv).1]

/-- The compression data admit a classical solution on (−1,1), but
none on a time set extending that interval through t = 1. -/
theorem compression_breaks (L : Law) :
    (∃ F : Classical L (Ioo (-1:ℝ) 1), ∀ x,
      F.R.val 0 x = compression.R x ∧ F.S.val 0 x = compression.S) ∧
    ¬∃ G : Classical L (Ioc (-1:ℝ) 1), ∀ x,
      G.R.val 0 x = compression.R x ∧ G.S.val 0 x = compression.S := by
  constructor
  · refine ⟨compression.classical L compression_smooth compression_regular, fun x => ?_⟩
    have he : foot compression.V 0 x = x := by simpa [ray] using compression.causal.hit 0 x
    exact ⟨congrArg compression.R he, rfl⟩
  · apply compression.breaking L compression_smooth (ξ := 0) one_pos
      isOpen_Ioo (fun _ hs => ⟨by linarith [hs.1], hs.2⟩) compression_regular _
      Ioo_subset_Ioc_self (right_mem_Ioc.mpr (by norm_num))
    rw [jac, velocity_deriv]
    norm_num [compression]

end Data


end PhyslibElectromagnetism.Curved.Fast
