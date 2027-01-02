/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Variation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stationarity of the covariant Maxwell action

In an open chart we integrate the **change** in the Lagrangian. This works
even when the background has infinite action. Smooth tests are compactly
supported inside the chart. Integration by parts uses the coordinate Haar
measure with the metric density already in the integrand. The fundamental
lemma of the calculus of variations then gives a pointwise equation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved
open MeasureTheory SpaceTime
open scoped SpaceTime ContDiff


/-- Change in the action for A ↦ A + s u dxʲ. The background source term
cancels. F is the unperturbed two-form, w = √(−det g), gi the inverse
metric and J the contravariant four-current. -/
def actionChange (w : SpaceTime 3 → ℝ) (gi F : SpaceTime 3 → Tensor)
    (J : SpaceTime 3 → Form) (j : Idx) (u : SpaceTime 3 → ℝ) (s : ℝ) : ℝ :=
  ∫ x, lagrangian (w x) (gi x) (fun a b =>
    F x a b + s * wedge j (fun i => ∂_ i u x) a b) (0 + s * J x j * u x) -
    lagrangian (w x) (gi x) (F x) 0

/-- Stationarity under every compactly supported smooth component test. -/
def stationary (U : Set (SpaceTime 3)) (w : SpaceTime 3 → ℝ)
    (gi F : SpaceTime 3 → Tensor) (J : SpaceTime 3 → Form) : Prop :=
  ∀ (j : Idx) (u : SpaceTime 3 → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
    tsupport u ⊆ U → HasDerivAt (actionChange w gi F J j u) 0 0

/-- Smoothness required on the open set U only. F need not have a global
potential. The symmetry assumptions are algebraic on the whole chart. -/
structure RegularAction (U : Set (SpaceTime 3)) (w : SpaceTime 3 → ℝ)
    (gi F : SpaceTime 3 → Tensor) (J : SpaceTime 3 → Form) : Prop where
  isOpen : IsOpen U
  symm : ∀ x i j, gi x i j = gi x j i
  skew : ∀ x i j, F x i j = -F x j i
  volume : ContinuousOn w U
  inverse : ∀ i j, ContinuousOn (fun x => gi x i j) U
  source : ∀ j, ContinuousOn (fun x => w x * J x j) U
  density : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ 1 (fun y => flux w gi F y i j) x

variable {U : Set (SpaceTime 3)} {w : (SpaceTime 3) → ℝ} {gi F : (SpaceTime 3) → Tensor} {J : (SpaceTime 3) → Form}
  {u : (SpaceTime 3) → ℝ}

private theorem supported {f : (SpaceTime 3) → ℝ} (hu : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hf : ContinuousOn f U) (hz : ∀ x, x ∉ tsupport u → f x = 0) : Integrable f := by
  have h : Function.support f ⊆ tsupport u := by
    intro x hx
    by_contra hn
    exact hx (hz x hn)
  exact (integrableOn_iff_integrable_of_support_subset h).mp
    (ContinuousOn.integrableOn_compact hu (hf.mono hs))

private theorem dcont (h : RegularAction U w gi F J) (i j : Idx) :
    ContinuousOn (∂_ i (fun y => flux w gi F y i j)) U := by
  intro x hx
  exact (((h.density i j x hx).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

private theorem weak (h : RegularAction U w gi F J) (j : Idx)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ U) :
    let H := flux w gi F
    Integrable (fun x => ∑ i, H x i j * ∂_ i u x) ∧
    (∫ x, ∑ i, H x i j * ∂_ i u x) = -∫ x, divergence H x j * u x := by
  let H (i : Idx) (x : (SpaceTime 3)) := flux w gi F x i j
  have h1 (i : Idx) : ContinuousOn (H i) U :=
    fun x hx => (h.density i j x hx).continuousAt.continuousWithinAt
  have h2 (i : Idx) : Continuous (∂_ i u) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h3 (i : Idx) : Integrable (fun x => H i x * ∂_ i u x) :=
    supported hc hs ((h1 i).mul (h2 i).continuousOn)
      (fun x hx => by simp [SpaceTime.deriv_eq, fderiv_of_notMem_tsupport ℝ hx])
  have h4 (i : Idx) : Integrable (fun x => ∂_ i (H i) x * u x) :=
    supported hc hs ((dcont h i j).mul hu.continuous.continuousOn)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have h5 (i : Idx) : (∫ x, H i x * ∂_ i u x) = -∫ x, ∂_ i (H i) x * u x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := Lorentz.Vector.basis i) (f := H i) (g := u) (h4 i) (h3 i)
      (supported hc hs ((h1 i).mul hu.continuous.continuousOn)
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]))
      (fun x hx => (h.density i j x (hs hx)).differentiableAt one_ne_zero)
      (fun x _ => hu.differentiable (by simp) x)
  refine ⟨integrable_finsetSum _ (fun i _ => h3 i), ?_⟩
  change (∫ x, ∑ i, H i x * ∂_ i u x) = -∫ x, (∑ i, ∂_ i (H i) x) * u x
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h3 i), integral_finsetSum _ (fun i _ => h4 i)]
  simp only [h5, Finset.sum_neg_distrib]

private theorem quad (h : RegularAction U w gi F J) (j : Idx)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ U) :
    Integrable (fun x => lagrangian (w x) (gi x) (wedge j (fun i => ∂_ i u x)) 0) := by
  have hd (i : Idx) : Continuous (∂_ i u) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp (i k : Idx) : Continuous (fun x => if k = j then ∂_ i u x else 0) := by
    by_cases he : k = j
    · simpa [he] using hd i
    · simp [he, continuous_const]
  have hw (i k : Idx) : ContinuousOn (fun x => wedge j (fun l => ∂_ l u x) i k) U :=
    ((hp i k).sub (hp k i)).continuousOn
  apply supported hc hs
  · unfold lagrangian invariant raise
    exact h.volume.mul (continuousOn_const.sub ((continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun k _ => (hw i k).mul (continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ =>
          ((h.inverse i a).mul (h.inverse k b)).mul (hw a b))).div_const _))
  · intro x hx
    simp [lagrangian, invariant, wedge, curl, SpaceTime.deriv_eq,
      fderiv_of_notMem_tsupport ℝ hx]

/-- First variation after integration by parts, with the full metric
density differentiated. No field equation or boundary term is assumed. -/
theorem variation (h : RegularAction U w gi F J) (j : Idx)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ U) :
    HasDerivAt (actionChange w gi F J j u)
      (∫ x, u x * (w x * J x j + divergence (flux w gi F) x j / (4 * Real.pi))) 0 := by
  let H := flux w gi F
  let B (x : (SpaceTime 3)) := ∑ i, H x i j * ∂_ i u x
  let C (x : (SpaceTime 3)) := w x * J x j * u x
  let D (x : (SpaceTime 3)) := lagrangian (w x) (gi x) (wedge j (fun i => ∂_ i u x)) 0
  have hc' : Integrable C := supported hc hs ((h.source j).mul hu.continuous.continuousOn)
    (fun x hx => by simp [C, image_eq_zero_of_notMem_tsupport hx])
  have hd : Integrable D := quad h j hu hc hs
  obtain ⟨hb, hib⟩ := weak h j hu hc hs
  have hb' : Integrable B := hb
  have he : actionChange w gi F J j u = fun s =>
      s * ((∫ x, C x) - (∫ x, B x) / (4 * Real.pi)) + s ^ 2 * (∫ x, D x) := by
    funext s
    unfold actionChange
    simp_rw [lagrangian_change _ _ _ (h.symm _) (h.skew _)]
    change (∫ x, s * (C x - B x / (4 * Real.pi)) + s ^ 2 * D x) = _
    have ht : Integrable (fun x => C x - B x / (4 * Real.pi)) :=
      hc'.sub (hb'.div_const _)
    rw [integral_add (ht.const_mul s) (hd.const_mul (s ^ 2)),
      integral_const_mul, integral_const_mul, integral_sub hc' (hb'.div_const _), integral_div]
  have hdiv : ContinuousOn (fun x => divergence H x j) U :=
    continuousOn_finsetSum _ fun i _ => dcont h i j
  have hi : Integrable (fun x => divergence H x j * u x) :=
    supported hc hs (hdiv.mul hu.continuous.continuousOn)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have he' : (fun x => u x * (w x * J x j + divergence H x j / (4 * Real.pi))) =
      fun x => C x + divergence H x j * u x / (4 * Real.pi) := by
    funext x
    unfold C
    ring
  rw [he, he', integral_add hc' (hi.div_const _), integral_div]
  change (∫ x, B x) = -∫ x, divergence H x j * u x at hib
  rw [hib, neg_div, sub_neg_eq_add]
  simpa [Pi.add_def] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((∫ x, C x) + (∫ x, divergence H x j * u x) / (4 * Real.pi))).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, D x)))

/-- The inhomogeneous Maxwell equations are equivalent to stationarity
of the covariant action on the open chart. With Fᵢ₀ = Eᵢ the sign on
the first-index divergence is negative. -/
theorem stationary_iff (h : RegularAction U w gi F J) :
    stationary U w gi F J ↔
      ∀ x ∈ U, ∀ j, divergence (flux w gi F) x j = -(4 * Real.pi) * w x * J x j := by
  let R (j : Idx) (x : (SpaceTime 3)) := w x * J x j + divergence (flux w gi F) x j / (4 * Real.pi)
  have hr (j : Idx) (x : (SpaceTime 3)) : R j x = 0 ↔
      divergence (flux w gi F) x j = -(4 * Real.pi) * w x * J x j := by
    unfold R
    rw [add_comm, add_eq_zero_iff_eq_neg, div_eq_iff (by positivity)]
    ring_nf
  constructor
  · intro hstat x hx j
    apply (hr j x).mp
    have hcont : ContinuousOn (R j) U :=
      (h.source j).add ((continuousOn_finsetSum _ fun i _ => dcont h i j).div_const _)
    have ha := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn (μ := volume) h.isOpen.measurableSet)
      (fun v hv hc hs => (variation h j hv hc hs).unique (hstat j v hv hc hs))
    exact Measure.eqOn_open_of_ae_eq (ae_restrict_iff' h.isOpen.measurableSet |>.mpr ha)
      h.isOpen hcont (continuousOn_const (c := (0 : ℝ))) hx
  · intro he j v hv hc hs
    have hi : (∫ x, v x * R j x) = 0 := by
      have hh (x : (SpaceTime 3)) : v x * R j x = 0 := by
        by_cases hx : x ∈ U
        · rw [(hr j x).mpr (he x hx j), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_mul]
      simp [hh]
    nth_rw 1 [← hi]
    exact variation h j hv hc hs

end PhyslibElectromagnetism.Curved
