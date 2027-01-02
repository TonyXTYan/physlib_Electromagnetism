/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CoupledAction
public import PhyslibElectromagnetism.Curved.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Palatini variation at an arbitrary affine connection

We allow torsion, with Physlib's derivative index first in Γᵏᵢⱼ.
The metric enters the action through its inverse and the determinant.
The Maxwell field is a fixed two-form independent of the connection.

Subtract the variation at the Levi-Civita connection, whose boundary
term integrates to zero for compact tests by Curved.CoupledAction.
An exact finite-parameter identity leaves the bilinear term from the
quadratic products in Ricci. Localisation by smooth tests determines
its pointwise kernel. Conventions are (−,+,+,+), G = c = 1 and
Gaussian electromagnetic units.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity.Palatini
open GeneralRelativity Finset MeasureTheory
open scoped SpaceTime Topology ContDiff

/-- The connection components are C¹ on the patch. No symmetry or
metric compatibility is imposed. -/
def Smooth (Γ : Connection) (U : Set (SpaceTime 3)) : Prop :=
  ∀ x ∈ U, ∀ i j k, ContDiffAt ℝ 1 (fun y => Γ y i j k) x

/-- The coupled action at Γ + sL with the metric varied in the
direction u v ⊗ v. The integral includes the volume density. -/
def actionAt (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (K : Set (SpaceTime 3)) (v : Form) (u : SpaceTime 3 → ℝ)
    (L : Connection) (s : ℝ) :=
  ∫ x in K, coupled Λ (metricPath (C.ginvComp x) v (u x) s)
    (ricci (Γ + s • L) x) (F x)

/-- The first variation at fixed metric, with the constant factor
1/(16π) omitted. It pairs a direction with the connection difference. -/
def bulk (C : CoordinateMetric 3) (Γ : Connection) (x : SpaceTime 3) (D : Slots) :=
  weight C x * cross (C.ginvComp x) (Γ x - C.christoffel x) D

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {F : SpaceTime 3 → Tensor}
  {U K : Set (SpaceTime 3)} {u : SpaceTime 3 → ℝ} {Γ L : Connection}

/-- C² regularity of the metric ensures the needed C¹ regularity of
the Levi-Civita connection. -/
theorem smooth_christoffel (h : Patch C F U) : Smooth C.christoffel U :=
  fun y hy => (h.regular y hy).smooth_connection

/-- Adding a constant multiple of a test tensor preserves regularity. -/
theorem Smooth.add_test (hg : Smooth Γ U) (t : Test U K u L) (s : ℝ) :
    Smooth (Γ + s • L) U :=
  fun y hy a b c => (hg y hy a b c).add
    (contDiffAt_const.mul (t.perturb a b c).contDiffAt)

private theorem continuous_ricci (hg : Smooth Γ U) (i j : Idx) :
    ContinuousOn (fun y => ricci Γ y i j) U := by
  have a (k i j : Idx) : ContinuousOn (fun y => Γ y k i j) U :=
    fun y hy => (hg y hy k i j).continuousAt.continuousWithinAt
  have b (l k i j : Idx) : ContinuousOn (∂_ l (fun y => Γ y k i j)) U :=
    fun y hy => ((hg y hy k i j).continuousAt_fderiv
      one_ne_zero |>.clm_apply continuousAt_const).continuousWithinAt
  unfold ricci riemannOfConnectionComp
  exact continuousOn_finsetSum _ fun k _ => ((b k k j i).sub (b j k k i)).add
    (continuousOn_finsetSum _ fun l _ =>
      ((a k k l).mul (a l j i)).sub ((a k j l).mul (a l k i)))

private theorem continuous_density (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ) :
    ContinuousOn (fun y => coupled Λ (C.ginvComp y) (ricci Γ y) (F y)) U := by
  have w : ContinuousOn (weight C) U :=
    fun y hy => (h.regular y hy).diff_weight.continuousAt.continuousWithinAt
  have b (i j : Idx) : ContinuousOn (fun y => C.ginvComp y i j) U :=
    fun y hy => ((h.regular y hy).diff_inv i j).continuousAt.continuousWithinAt
  have r : ContinuousOn (fun y => pair (C.ginvComp y) (ricci Γ y)) U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (b i j).mul (continuous_ricci hg i j)
  have f : ContinuousOn (fun y => invariant (C.ginvComp y) (F y)) U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (h.field i j).mul (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun k _ =>
        ((b i a).mul (b j k)).mul (h.field a k))
  exact ((w.mul (r.sub continuousOn_const)).div_const _).add
    (w.mul (continuousOn_const.sub (f.div_const _)))

private theorem continuous_bulk (h : Patch C F U) (hg : Smooth Γ U) {D : SpaceTime 3 → Slots}
    (hd : ∀ a b c, ContinuousOn (fun y => D y a b c) U) :
    ContinuousOn (fun y => bulk C Γ y (D y)) U := by
  have w : ContinuousOn (weight C) U :=
    fun y hy => (h.regular y hy).diff_weight.continuousAt.continuousWithinAt
  have b (i j : Idx) : ContinuousOn (fun y => C.ginvComp y i j) U :=
    fun y hy => ((h.regular y hy).diff_inv i j).continuousAt.continuousWithinAt
  have d (a i j : Idx) : ContinuousOn (fun y => (Γ y - C.christoffel y) a i j) U :=
    fun y hy => ((hg y hy a i j).sub
      (smooth_christoffel h y hy a i j)).continuousAt.continuousWithinAt
  unfold bulk cross
  exact w.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (b i j).mul (continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun a _ =>
      (((hd k k a).mul (d a j i)).add ((d k k a).mul (hd a j i))).sub
        (((hd k j a).mul (d a k i)).add ((d k j a).mul (hd a k i)))))

private theorem partial_add (hg : ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x)
    (hl : ∀ a b c, DifferentiableAt ℝ (fun y => L y a b c) x)
    (s : ℝ) (i a b c : Idx) :
    ∂_ i (fun y => (Γ + s • L) y a b c) x =
      ∂_ i (fun y => Γ y a b c) x + s * ∂_ i (fun y => L y a b c) x := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [SpaceTime.deriv_add_at i (hg a b c) ((hl a b c).const_mul s),
    SpaceTime.deriv_const_mul_at i s (hl a b c)]

private theorem scalar_change (h : Regular C x)
    (hg : ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x)
    (hl : ∀ a b c, DifferentiableAt ℝ (fun y => L y a b c) x) (s : ℝ) :
    pair (C.ginvComp x) (ricci (Γ + s • L) x) =
      pair (C.ginvComp x) (ricci (C.christoffel + s • L) x) +
        (pair (C.ginvComp x) (ricci Γ x) - pair (C.ginvComp x) (ricci C.christoffel x)) +
        s * cross (C.ginvComp x) (Γ x - C.christoffel x) (L x) := by
  have hc := C.christoffel_differentiableAt h.interior h.smooth
  simp only [pair, cross, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold ricci riemannOfConnectionComp
  simp only [partial_add hg hl, partial_add hc hl, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [mul_add, mul_sum]
  ring_nf
  simp only [sum_add_distrib, sum_sub_distrib]
  ring

private theorem density_change (h : Regular C x)
    (hg : ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x)
    (hl : ∀ a b c, DifferentiableAt ℝ (fun y => L y a b c) x)
    (Λ s : ℝ) (f : Tensor) :
    coupled Λ (C.ginvComp x) (ricci (Γ + s • L) x) f =
      coupled Λ (C.ginvComp x) (ricci (C.christoffel + s • L) x) f +
      (coupled Λ (C.ginvComp x) (ricci Γ x) f -
        coupled Λ (C.ginvComp x) (ricci C.christoffel x) f) +
      s * (bulk C Γ x (L x) / (16 * Real.pi)) := by
  unfold coupled einsteinHilbert bulk weight
  rw [scalar_change h hg hl]
  ring

/-- Actual compactly tested derivative at an arbitrary connection.
The spacetime derivative terms integrate away by subtracting the
Levi-Civita calculation. No field equation is assumed. -/
theorem connection_variation (h : Patch C F U) (hg : Smooth Γ U) (t : Test U K 0 L)
    (Λ : ℝ) :
    HasDerivAt (actionAt C Λ F Γ K 0 0 L)
      ((∫ x in K, bulk C Γ x (L x)) / (16 * Real.pi)) 0 := by
  let E (G : Connection) (y : SpaceTime 3) := coupled Λ (C.ginvComp y) (ricci G y) (F y)
  let P := C.christoffel
  have ci (G : Connection) (hd : Smooth G U) : IntegrableOn (E G) K :=
    ((continuous_density h hd Λ).mono t.inside).integrableOn_compact t.compact
  have hp : Smooth P U := smooth_christoffel h
  have cb := continuous_bulk h hg (D := L)
    (fun a i j => (t.perturb a i j).continuous.continuousOn)
  have eq : actionAt C Λ F Γ K 0 0 L = fun s =>
      action C Λ F K 0 0 L s + (∫ x in K, (E Γ x - E P x)) +
        s * ((∫ x in K, bulk C Γ x (L x)) / (16 * Real.pi)) := by
    funext s
    have eb : ∀ y ∈ K, E (Γ + s • L) y =
        E (P + s • L) y + (E Γ y - E P y) + s * (bulk C Γ y (L y) / (16*Real.pi)) :=
      fun y hy => density_change (h.regular y (t.inside hy))
        (fun a i j => (hg y (t.inside hy) a i j).differentiableAt one_ne_zero)
        (t.diff y) Λ s (F y)
    have hm (y : SpaceTime 3) :
        metricPath (C.ginvComp y) 0 ((0 : SpaceTime 3 → ℝ) y) s = C.ginvComp y := by
      funext i j
      simp [metricPath]
    unfold actionAt action density
    simp only [hm]
    change (∫ y in K, E (Γ + s • L) y) =
      (∫ y in K, E (P + s • L) y) + _ + _
    have e₁ := ci _ (hp.add_test t s)
    have e₂ : IntegrableOn (fun y => E Γ y - E P y) K :=
      (ci _ hg).sub (ci _ hp)
    have e₁₂ : IntegrableOn (fun y => E (P + s • L) y + (E Γ y - E P y)) K :=
      e₁.add e₂
    have e₃ := (((cb.mono t.inside).integrableOn_compact (μ := volume) t.compact).div_const
      (16 * Real.pi)).const_mul s
    rw [setIntegral_congr_fun t.compact.measurableSet eb, integral_add e₁₂ e₃,
      integral_add e₁ e₂, integral_const_mul, integral_div]
  have h0 : HasDerivAt (action C Λ F K 0 0 L) 0 0 := by
    simpa using variation h t Λ 0
  rw [eq]
  simpa using ((h0.add_const (∫ x in K, (E Γ x - E P x))).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const ((∫ x in K, bulk C Γ x (L x)) / (16 * Real.pi))))

/-- Stationarity for compact changes of the connection at fixed
metric. The predicate selects all directions or only symmetric ones. -/
def Critical (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (U : Set (SpaceTime 3)) (allowed : Slots → Prop) : Prop :=
  ∀ K L, Test U K 0 L → (∀ y, allowed (L y)) → HasDerivAt (actionAt C Λ F Γ K 0 0 L) 0 0

private theorem scalar_test {f : SpaceTime 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ U) (D : Slots) :
    Test U (tsupport f) 0 (fun y => f y • D) := by
  refine ⟨hk, hs, contDiff_const, by simp, ?_, ?_⟩
  · intro a i j
    exact (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mul contDiff_const
  · intro a i j
    exact tsupport_mul_subset_left (f := f) (g := fun _ => D a i j)

/-- The fundamental lemma turns compact stationarity into a pointwise
condition. It suffices that admissible directions are closed under
multiplication by a scalar. -/
theorem critical_iff (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ)
    (allowed : Slots → Prop) (sc : ∀ (s : ℝ) D, allowed D → allowed (s • D)) :
    Critical C Λ F Γ U allowed ↔
      ∀ x ∈ U, ∀ D, allowed D → cross (C.ginvComp x) (Γ x - C.christoffel x) D = 0 := by
  constructor
  · intro e y hy D hD
    have hb := continuous_bulk h hg (D := fun _ => D) (fun _ _ _ => continuousOn_const)
    have ha := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hb.locallyIntegrableOn (μ := volume) h.isOpen.measurableSet)
    have weak : ∀ᵐ x, x ∈ U → bulk C Γ x D = 0 := by
      apply ha
      intro f hf hk hs
      let L : Connection := fun x => f x • D
      have t := scalar_test hf hk hs D
      have he := (connection_variation h hg t Λ).unique (e _ L t (fun x => sc _ D hD))
      have hz := (div_eq_zero_iff.mp he).resolve_right (by positivity)
      have hm : (fun x => bulk C Γ x (f x • D)) = fun x => f x • bulk C Γ x D := by
        funext x
        rw [bulk, cross_smul, bulk, smul_eq_mul, mul_left_comm]
      rw [hm, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])] at hz
      exact hz
    have hp := Measure.eqOn_open_of_ae_eq (ae_restrict_iff' h.isOpen.measurableSet |>.mpr weak)
      h.isOpen hb (continuousOn_const (c := (0 : ℝ))) hy
    exact (mul_eq_zero.mp hp).resolve_left (h.regular y hy).positive.ne'
  · intro e K L t hL
    have he : (∫ x in K, bulk C Γ x (L x)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [bulk, e x (t.inside hx) _ (hL x), mul_zero]
    simpa only [he, zero_div] using connection_variation h hg t Λ

/-- The covector left undetermined by the action, extracted from a
fixed diagonal entry of the connection difference. -/
def freedom (C : CoordinateMetric 3) (Γ : Connection) (y : SpaceTime 3) (i : Idx) :=
  Γ y (Sum.inl 0) i (Sum.inl 0) - C.christoffel y (Sum.inl 0) i (Sum.inl 0)

/-- The projective covector has the same C¹ regularity as the
connections. -/
theorem freedom_smooth (h : Patch C F U) (hg : Smooth Γ U)
    (hx : x ∈ U) (i : Idx) : ContDiffAt ℝ 1 (fun y => freedom C Γ y i) x :=
  (hg x hx _ i _).sub (smooth_christoffel h x hx _ i _)

/-- An unrestricted stationary connection differs from Levi-Civita
exactly by a projective shift. This also gives a canonical choice of
the unique covector producing the difference. -/
theorem critical_iff_projective (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ) :
    Critical C Λ F Γ U (fun _ => True) ↔
      ∀ x ∈ U, Γ x = C.christoffel x + shift (freedom C Γ x) := by
  rw [critical_iff h hg Λ _ (fun _ _ _ => trivial)]
  constructor
  · intro e y hy
    obtain ⟨V,hV⟩ := (cross_zero_iff (h.regular y hy) _).mp (fun D => e y hy D trivial)
    have eq : freedom C Γ y = V := by
      funext i
      have hv := congrArg (fun A : Slots => A (Sum.inl 0) i (Sum.inl 0)) hV
      simpa [freedom, shift] using hv
    rw [eq, ← hV, add_sub_cancel]
  · intro e y hy D _
    rw [e y hy, add_sub_cancel_left]
    exact cross_shift _ _ _

/-- When Γ is torsion free, stationarity under just the symmetric
connection perturbations characterises the Levi-Civita connection.
The equality is on the regular patch. -/
theorem critical_iff_leviCivita (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ)
    (sym : ∀ y ∈ U, TorsionFree (Γ y)) :
    Critical C Λ F Γ U TorsionFree ↔ ∀ y ∈ U, Γ y = C.christoffel y := by
  have sc (s : ℝ) (A : Slots) (ha : TorsionFree A) : TorsionFree (s • A) := by
    intro a i j
    simp only [Pi.smul_apply, ha a i j]
  rw [critical_iff h hg Λ _ sc]
  constructor
  · intro e y hy
    have ha : TorsionFree (Γ y - C.christoffel y) := by
      intro a i j
      simp only [Pi.sub_apply, sym y hy a i j, C.christoffel_symm y a i j]
    exact sub_eq_zero.mp (symmetric_kernel (h.regular y hy) ha (e y hy))
  · intro e y hy D _
    rw [e y hy, sub_self]
    simp [cross]

end PhyslibElectromagnetism.Curved.Gravity.Palatini
