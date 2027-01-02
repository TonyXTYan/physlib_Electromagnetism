/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.EinsteinHilbert
public import PhyslibElectromagnetism.Curved.CompactVariation

/-!
# Compact connection variations

C² regularity of the covariant metric ensures that the Christoffel
symbols and the weighted inverse metric are C¹ on the open patch. A
compactly supported C¹ connection perturbation therefore produces a
C¹ compactly supported Palatini boundary current, even if the metric
is singular outside the patch. Integrating its divergence gives zero.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open GeneralRelativity MeasureTheory
open scoped SpaceTime Topology ContDiff

private theorem cprod {ι : Type*} (s : Finset ι) {a : ι → SpaceTime 3 → ℝ} {x : SpaceTime 3}
    (h : ∀ i, ContDiffAt ℝ 1 (a i) x) :
    ContDiffAt ℝ 1 (fun y => ∏ i ∈ s, a i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

private theorem cdet {M : SpaceTime 3 → Matrix Idx Idx ℝ} {x : SpaceTime 3}
    (h : ∀ i j, ContDiffAt ℝ 1 (fun y => M y i j) x) :
    ContDiffAt ℝ 1 (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (cprod _ (fun i => h (σ i) i))

variable {C : CoordinateMetric 3} {x : SpaceTime 3}

namespace Regular
variable (h : Regular C x)
include h

/-- C² metric components suffice for the C¹ inverse used here. -/
theorem smooth_inverse (i j : Idx) :
    ContDiffAt ℝ 1 (fun y => C.ginvComp y i j) x := by
  have hg (a b : Idx) : ContDiffAt ℝ 1 (fun y => C.gMatrix y a b) x :=
    (h.smooth a b).of_le (by decide)
  have hn := (Matrix.isUnit_det_of_right_inverse (C.gMatrix_mul_ginvMatrix h.mem)).ne_zero
  have ha : ContDiffAt ℝ 1 (fun y => (C.gMatrix y).adjugate i j) x := by
    simp_rw [Matrix.adjugate_apply]
    refine cdet fun r c => ?_
    by_cases e : r = j
    · subst r
      simp [Matrix.updateRow_self, contDiffAt_const]
    · simp only [Matrix.updateRow_ne e]
      exact hg r c
  have hv : ContDiffAt ℝ 1 (fun y => (C.gMatrix y)⁻¹ i j) x := by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    exact ((cdet hg).inv hn).mul ha
  apply hv.congr_of_eventuallyEq
  exact Filter.Eventually.mono h.interior fun y hy =>
    congrFun (congrFun (C.ginvMatrix_eq_inv hy) i) j

/-- On a regular patch the inverse metric density is C¹ in the chart coordinates. -/
theorem smooth_weighted (i j : Idx) :
    ContDiffAt ℝ 1 (fun y => weighted C y i j) x := by
  have d := cdet (M := C.ginvMatrix) h.smooth_inverse
  have hp := neg_pos.mpr h.negative
  exact ((d.neg.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').mul (h.smooth_inverse i j)

/-- The Levi-Civita connection is C¹ at each regular event. -/
theorem smooth_connection (k i j : Idx) :
    ContDiffAt ℝ 1 (fun y => C.christoffel y k i j) x := by
  have d (a b c : Idx) : ContDiffAt ℝ 1 (∂_ a (fun y => C.gComp y b c)) x :=
    ((h.smooth b c).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  unfold CoordinateMetric.christoffel
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ => (h.smooth_inverse k l).mul
    (((d i j l).add (d j i l)).sub (d l i j)))

/-- Ricci components are continuous wherever the chart metric is regular and C². -/
theorem continuous_ricci (i j : Idx) :
    ContinuousAt (fun y => C.ricciComp y i j) x := by
  have a (k i j : Idx) := (h.smooth_connection k i j).continuousAt
  have b (l k i j : Idx) : ContinuousAt (∂_ l (fun y => C.christoffel y k i j)) x :=
    ((h.smooth_connection k i j).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  change ContinuousAt (fun y => ricci C.christoffel y i j) x
  unfold ricci riemannOfConnectionComp
  have cs {f : Idx → SpaceTime 3 → ℝ} (hf : ∀ i, ContinuousAt (f i) x) :
      ContinuousAt (fun y => ∑ i, f i y) x :=
    tendsto_finsetSum _ (fun i _ => hf i)
  exact cs fun k => ((b k k j i).sub (b j k k i)).add
    (cs fun l =>
      ((a k k l).mul (a l j i)).sub ((a k j l).mul (a l k i)))

end Regular

/-- Assumptions on the open chart. No regularity outside U is needed. -/
structure Patch (C : CoordinateMetric 3) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop where
  isOpen : IsOpen U
  regular : ∀ x ∈ U, Regular C x
  field : ∀ i j, ContinuousOn (fun x => F x i j) U
  skew : ∀ x ∈ U, ∀ i j, F x i j = -F x j i

/-- Common compact region for the metric and connection perturbations. -/
structure Test (U K : Set (SpaceTime 3)) (u : SpaceTime 3 → ℝ) (L : Connection) : Prop where
  compact : IsCompact K
  inside : K ⊆ U
  scalar : ContDiff ℝ ∞ u
  support : tsupport u ⊆ K
  perturb (a i j : Idx) : ContDiff ℝ 1 (fun y => L y a i j)
  localised (a i j : Idx) : tsupport (fun y => L y a i j) ⊆ K

variable {U K : Set (SpaceTime 3)} {u : SpaceTime 3 → ℝ} {L : Connection}
  {F : SpaceTime 3 → Tensor}

/-- Each component of a compact C¹ connection perturbation is differentiable. -/
theorem Test.diff (t : Test U K u L) (y : SpaceTime 3) (a i j : Idx) :
    DifferentiableAt ℝ (fun z => L z a i j) y :=
  (t.perturb a i j).differentiable one_ne_zero y

private theorem compact_integral (f : SpaceTime 3 → ℝ)
    (hc : IsCompact K) (hs : tsupport f ⊆ K) (hd : ContDiff ℝ 1 f) (i : Idx) :
    IntegrableOn (∂_ i f) K ∧ (∫ x in K, ∂_ i f x) = 0 := by
  have hcf : HasCompactSupport f := hc.of_isClosed_subset (isClosed_tsupport _) hs
  have hv : Continuous (∂_ i f) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hz (x : SpaceTime 3) (hx : x ∉ K) : ∂_ i f x = 0 := by
    simp [SpaceTime.deriv_eq, fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]
  have hi : Integrable (∂_ i f) :=
    (integrableOn_iff_integrable_of_support_subset
      (show Function.support (∂_ i f) ⊆ K from fun x h => by_contra fun hn => h (hz x hn))).mp
      (hv.continuousOn.integrableOn_compact hc)
  refine ⟨hi.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := Lorentz.Vector.basis i) (f := fun _ => (1 : ℝ)) (g := f)
    (by simp) (by simp only [one_mul]; exact hi)
    (by simpa using hd.continuous.integrable_of_hasCompactSupport hcf)
    (fun _ _ => differentiableAt_const _) (fun y _ => hd.differentiable one_ne_zero y)
  simpa [SpaceTime.deriv] using h

/-- The Palatini boundary term integrates to zero for every compact
connection perturbation in the regular chart. -/
theorem surface_integral (h : Patch C F U) (t : Test U K u L) :
    (∫ x in K, surface C L x) = 0 := by
  have aux (k : Idx) : IntegrableOn (∂_ k (boundary C L k)) K ∧
      (∫ x in K, ∂_ k (boundary C L k) x) = 0 := by
    have hs : tsupport (boundary C L k) ⊆ K := by
      apply closure_minimal _ t.compact.isClosed
      intro y hy
      by_contra hn
      have hz (a i j : Idx) : L y a i j = 0 :=
        by
          have he := image_eq_zero_of_notMem_tsupport (mt (@t.localised a i j y) hn)
          exact he
      exact hy (by simp [boundary, hz])
    apply compact_integral _ t.compact hs
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ K
    · have p := h.regular y (t.inside hy)
      unfold boundary
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((p.smooth_weighted i j).mul (t.perturb k j i).contDiffAt).sub
          ((p.smooth_weighted i k).mul (t.perturb j j i).contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs y) hy))
  unfold surface
  rw [integral_finsetSum _ (fun i _ => (aux i).1)]
  exact Finset.sum_eq_zero fun i _ => (aux i).2

end PhyslibElectromagnetism.Curved.Gravity
