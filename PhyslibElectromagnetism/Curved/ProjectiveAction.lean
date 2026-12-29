/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ConnectionAction
import Mathlib.Tactic.Ring

/-!
# The projective freedom of Einstein–Maxwell gravity

In the first-order formulation the affine connection enters through
gⁱʲ Ricᵢⱼ. Adding a projective one-form changes Ricci by its exterior
derivative and leaves the contraction unchanged. This cancellation
persists along the whole metric and connection test path, so the
stationary points are exactly the Einstein–Maxwell metrics with an
arbitrary projective shift of their Levi-Civita connection.
The two-form is held fixed and does not couple to the affine connection.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity.Palatini
open GeneralRelativity Finset MeasureTheory Filter
open scoped SpaceTime Topology

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {F : SpaceTime 3 → Tensor}
  {U K : Set (SpaceTime 3)} {u : SpaceTime 3 → ℝ} {Γ L : Connection}
  {V : SpaceTime 3 → Form}

/-- Add the identity endomorphism multiplied by the one-form V.
In components (Γ′)ᵏᵢⱼ = Γᵏᵢⱼ + δᵏⱼ Vᵢ. -/
def project (Γ : Connection) (V : SpaceTime 3 → Form) : Connection :=
  fun y => Γ y + shift (V y)

/-- The projective change in Ricci is precisely the exterior derivative
dV. In particular it is antisymmetric, even for a background with torsion. -/
theorem ricci_project (hg : ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x)
    (hv : ∀ b, DifferentiableAt ℝ (fun y => V y b) x) (i j : Idx) :
    ricci (project Γ V) x i j = ricci Γ x i j + field V x i j := by
  have d (k a b c : Idx) :
      ∂_ k (fun y => project Γ V y a b c) x =
        ∂_ k (fun y => Γ y a b c) x + if a = c then ∂_ k (fun y => V y b) x else 0 := by
    by_cases e : a = c
    · simp only [project, Pi.add_apply, shift, e, ite_true]
      exact SpaceTime.deriv_add_at _ (hg c b c) (hv b)
    · simp [project, shift, e]
  have e (k : Idx) :
      (∑ a, (project Γ V x k k a * project Γ V x a j i -
        project Γ V x k j a * project Γ V x a k i)) =
      ∑ a, (Γ x k k a * Γ x a j i - Γ x k j a * Γ x a k i) := by
    simp only [project, Pi.add_apply, shift, add_mul, mul_add, ite_mul, mul_ite, mul_zero,
      zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    split <;> ring
  unfold ricci riemannOfConnectionComp field curl
  simp only [d, e, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The Ricci scalar is insensitive to the projective one-form.
Only symmetry of the contracting array is needed. -/
theorem scalar_project (B : Tensor) (hs : ∀ i j, B i j = B j i)
    (hg : ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x)
    (hv : ∀ b, DifferentiableAt ℝ (fun y => V y b) x) :
    pair B (ricci (project Γ V) x) = pair B (ricci Γ x) := by
  have hz : pair B (field V x) = -pair B (field V x) := by
    unfold pair
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hs j i, field_skew V x j i, mul_neg]
  have he : pair B (field V x) = 0 := by linarith
  simp only [pair, ricci_project hg hv, mul_add, sum_add_distrib]
  exact add_eq_left.mpr he

private theorem ricci_congr {G H : Connection} (he : G =ᶠ[𝓝 x] H) :
    ricci G x = ricci H x := by
  have hc (a b c k : Idx) : ∂_ k (fun y => G y a b c) x = ∂_ k (fun y => H y a b c) x :=
    SpaceTime.deriv_congr_nhds k (he.mono (fun _ h => congrArg (fun f : Slots => f a b c) h))
  funext i j
  simp only [ricci, riemannOfConnectionComp, hc, he.eq_of_nhds]

/-- Smooth projective shifts preserve the regularity required of the
connection on the open patch. -/
theorem smooth_project (hg : Smooth Γ U)
    (hv : ∀ y ∈ U, ∀ i, ContDiffAt ℝ 1 (fun z => V z i) y) :
    Smooth (project Γ V) U := by
  intro y hy a b c
  by_cases e : a = c
  · simp only [project, Pi.add_apply, shift, e, ite_true]
    exact (hg y hy c b c).add (hv y hy b)
  · simp only [project, Pi.add_apply, shift, e, ite_false, add_zero]
    exact hg y hy a b c

/-- Each component of the free covector is determined by Γ and the
metric. The freedom concerns the choice of stationary connection. -/
theorem freedom_unique (eq : Γ x = project C.christoffel V x) :
    freedom C Γ x = V x := by
  funext i
  simp [freedom, eq, project, shift]

/-- The whole finite test path has the same action as its Levi-Civita
counterpart. The metric perturbation preserves symmetry for every s.
No restriction on the connection perturbation is needed. -/
theorem action_project (h : Patch C F U) (t : Test U K u L)
    (eq : ∀ y ∈ U, Γ y = project C.christoffel V y)
    (hv : ∀ y ∈ U, ∀ i, ContDiffAt ℝ 1 (fun z => V z i) y)
    (Λ : ℝ) (v : Form) :
    actionAt C Λ F Γ K v u L = Gravity.action C Λ F K v u L := by
  funext s
  unfold actionAt Gravity.action
  apply setIntegral_congr_fun t.compact.measurableSet
  intro y hy
  have hU := t.inside hy
  have near : (Γ + s • L) =ᶠ[𝓝 y] project (C.christoffel + s • L) V := by
    filter_upwards [h.isOpen.mem_nhds hU] with z hz
    simp only [project, Pi.add_apply, eq z hz]
    rw [add_right_comm]
  have sym (i j : Idx) :
      metricPath (C.ginvComp y) v (u y) s i j = metricPath (C.ginvComp y) v (u y) s j i := by
    unfold metricPath
    rw [C.ginvComp_symm (h.regular y hU).mem i j, mul_comm (v i)]
  have dg := ((smooth_christoffel h).add_test t s) y hU
  simp only [Gravity.density, coupled, einsteinHilbert]
  rw [ricci_congr near, scalar_project _ sym
    (fun a b c => (dg a b c).differentiableAt one_ne_zero)
    (fun i => (hv y hU i).differentiableAt one_ne_zero)]

/-- Simultaneous stationarity of the metric and affine connection
with the electromagnetic two-form held fixed. -/
def Joint (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (Γ : Connection) (U : Set (SpaceTime 3)) (allowed : Slots → Prop) : Prop :=
  ∀ K v u L, Test U K u L → (∀ y, allowed (L y)) →
    HasDerivAt (actionAt C Λ F Γ K v u L) 0 0

/-- The Einstein equation with electromagnetic stress on the open chart. -/
def Einstein (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop :=
  ∀ y ∈ U, ∀ i j, C.einsteinComp y i j + Λ * C.gComp y i j =
    8 * Real.pi * stress (C.gComp y) (C.ginvComp y) (F y) i j

variable {Λ : ℝ} {allowed : Slots → Prop}

/-- Every pure connection variation is among the simultaneous tests. -/
theorem Joint.critical (hs : Joint C Λ F Γ U allowed) :
    Critical C Λ F Γ U allowed :=
  fun K L t ha => hs K 0 0 L t ha

private theorem joint_of_projective (h : Patch C F U)
    (eq : ∀ y ∈ U, Γ y = project C.christoffel V y)
    (hv : ∀ y ∈ U, ∀ i, ContDiffAt ℝ 1 (fun z => V z i) y) (h0 : allowed 0) :
    Joint C Λ F Γ U allowed ↔ Einstein C Λ F U := by
  have he : Gravity.stationary C Λ F U ↔ Einstein C Λ F U := Gravity.stationary_iff h Λ
  rw [← he]
  constructor
  · intro hs K v u L t
    have t0 : Test U K u 0 := ⟨t.compact, t.inside, t.scalar, t.support,
      fun _ _ _ => contDiff_const, fun _ _ _ => by simp⟩
    have d := hs K v u 0 t0 (fun _ => h0)
    rw [action_project h t0 eq hv] at d
    have val := (Gravity.variation h t0 Λ v).unique d
    exact (Gravity.variation h t Λ v).congr_deriv val
  · intro hs K v u L t _
    rw [action_project h t eq hv]
    exact hs K v u L t

/-- Full classification with torsion allowed. The Euler equations
are exactly Einstein's equation and a Levi-Civita connection shifted
by a C¹ covector. The latter is unique once Γ is specified. -/
theorem joint_iff (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ) :
    Joint C Λ F Γ U (fun _ => True) ↔ Einstein C Λ F U ∧
      (∀ y ∈ U, Γ y = project C.christoffel (freedom C Γ) y) := by
  have hv : ∀ y ∈ U, ∀ i, ContDiffAt ℝ 1 (fun z => freedom C Γ z i) y :=
    fun _ hy => freedom_smooth h hg hy
  constructor
  · intro hs
    have eq : ∀ y ∈ U, Γ y = project C.christoffel (freedom C Γ) y :=
      (critical_iff_projective h hg Λ).mp hs.critical
    exact ⟨(joint_of_projective (allowed := fun _ => True) h eq hv trivial).mp hs, eq⟩
  · rintro ⟨he,eq⟩
    exact (joint_of_projective (allowed := fun _ => True) h eq hv trivial).mpr he

/-- Every C¹ covector gives a stationary connection on an Einstein
background. Its exterior derivative need not vanish. -/
theorem joint_project (h : Patch C F U) (he : Einstein C Λ F U)
    (hv : ∀ y ∈ U, ∀ i, ContDiffAt ℝ 1 (fun z => V z i) y) :
    Joint C Λ F (project C.christoffel V) U (fun _ => True) :=
  (joint_of_projective (allowed := fun _ => True) h (fun _ _ => rfl) hv trivial).mpr he

/-- With torsion excluded from both fields and variations, the
Levi-Civita connection is unique. No independent condition of metric
compatibility is needed. -/
theorem joint_symmetric_iff (h : Patch C F U) (hg : Smooth Γ U) (Λ : ℝ)
    (sym : ∀ y ∈ U, TorsionFree (Γ y)) :
    Joint C Λ F Γ U TorsionFree ↔
      Einstein C Λ F U ∧ ∀ y ∈ U, Γ y = C.christoffel y := by
  have reduceTests (eq : ∀ y ∈ U, Γ y = C.christoffel y) :
      Joint C Λ F Γ U TorsionFree ↔ Einstein C Λ F U := by
    apply joint_of_projective (V := fun _ _ => 0) h
    · intro y hy
      rw [eq y hy]
      funext a b c
      simp [project, shift]
    · exact fun _ _ _ => contDiffAt_const
    · exact fun _ _ _ => rfl
  constructor
  · intro hs
    have eq := (critical_iff_leviCivita h hg Λ sym).mp hs.critical
    exact ⟨(reduceTests eq).mp hs, eq⟩
  · rintro ⟨he,eq⟩
    exact (reduceTests eq).mpr he

/-- Trace of the torsion tensor with the last covariant index contracted. -/
def torsionTrace (A : Slots) (i : Idx) : ℝ := ∑ j, (A j i j - A j j i)

/-- The projective mode is precisely one third of the torsion trace
in four dimensions. -/
theorem torsionTrace_project (C : CoordinateMetric 3) (V : SpaceTime 3 → Form)
    (x : SpaceTime 3) (i : Idx) :
    torsionTrace (project C.christoffel V x) i = 3 * V x i := by
  calc
    _ = ∑ j, (V x i - if j = i then V x j else 0) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [project, Pi.add_apply, shift, ite_true, C.christoffel_symm x j i j]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ i), sum_const, card_univ]
      norm_num [Idx]
      ring

/-- Covariant derivative of the metric in the given affine connection. -/
def metricDerivative (C : CoordinateMetric 3) (Γ : Connection) (x : SpaceTime 3)
    (k i j : Idx) :=
  ∂_ k (fun y => C.gComp y i j) x -
    ((∑ a, Γ x a k i * C.gComp x a j) + ∑ a, Γ x a k j * C.gComp x i a)

/-- Projective nonmetricity has only a pure trace component. -/
theorem metricDerivative_project (h : Regular C x) (V : SpaceTime 3 → Form)
    (k i j : Idx) :
    metricDerivative C (project C.christoffel V) x k i j = -2 * V x k * C.gComp x i j := by
  simp only [metricDerivative, C.metric_compatibility h.mem, project, Pi.add_apply, shift,
    add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Under unrestricted stationarity, vanishing torsion trace or
metric compatibility separately fix the projective freedom. Either
condition determines the Levi-Civita connection. -/
theorem unique_at (h : Patch C F U) (hg : Smooth Γ U)
    (hs : Critical C Λ F Γ U (fun _ => True)) (hx : x ∈ U)
    (gauge : (∀ i, torsionTrace (Γ x) i = 0) ∨
      (∀ k i j, metricDerivative C Γ x k i j = 0)) :
    Γ x = C.christoffel x := by
  let V := freedom C Γ
  have eq : Γ x = project C.christoffel V x := (critical_iff_projective h hg Λ).mp hs x hx
  have hv (k : Idx) : V x k = 0 := by
    rcases gauge with ht | hm
    · have e := ht k
      rw [eq, torsionTrace_project] at e
      linarith
    · have he (i : Idx) : -2 * V x k * C.gComp x i k = 0 := by
        rw [← metricDerivative_project (h.regular x hx)]
        unfold metricDerivative
        rw [← eq]
        exact hm k i k
      have hc : -2 * V x k * (∑ i, C.ginvComp x k i * C.gComp x i k) = 0 := by
        rw [mul_sum]
        exact sum_eq_zero fun i _ => by rw [mul_left_comm, he, mul_zero]
      rw [C.sum_ginv_mul_g (h.regular x hx).mem, ite_eq_left rfl] at hc
      linarith
  rw [eq]
  funext a b c
  simp [project, shift, hv]

/-- Unrestricted stationarity really does admit torsion. On every
nonempty regular patch, the shift by dt + t dx gives a stationary
connection distinct from Levi-Civita. Even their Ricci tensors differ,
since the one-form is not closed. -/
theorem nonunique (h : Patch C F U) (Λ : ℝ) (hx : x ∈ U) :
    ∃ Γ, Smooth Γ U ∧ Critical C Λ F Γ U (fun _ => True) ∧
      Γ x ≠ C.christoffel x ∧ (¬ TorsionFree (Γ x)) ∧
      ricci Γ x ≠ ricci C.christoffel x := by
  let V : SpaceTime 3 → Form := fun y i =>
    if i = Sum.inl 0 then 1 else if i = Sum.inr 0 then y (Sum.inl 0) else 0
  have hv (y : SpaceTime 3) (i : Idx) : ContDiffAt ℝ 1 (fun z => V z i) y := by
    unfold V
    split_ifs
    · exact contDiffAt_const
    · exact SpaceTime.contDiffAt_coord (Sum.inl 0) 1 y
    · exact contDiffAt_const
  let G := project C.christoffel V
  have hg : Smooth G U := smooth_project (smooth_christoffel h) (fun y _ => hv y)
  have nt : ¬ TorsionFree (G x) := by
    intro ht
    have e : torsionTrace (G x) (Sum.inl 0) = 0 :=
      sum_eq_zero fun j _ => sub_eq_zero.mpr (ht _ _ _)
    unfold G at e
    rw [torsionTrace_project] at e
    norm_num [V] at e
  refine ⟨G, hg, (critical_iff_projective h hg Λ).mpr ?_, ?_, nt, ?_⟩
  · intro y _
    rw [freedom_unique (show G y = project C.christoffel V y from rfl)]
    rfl
  · intro e
    apply nt
    rw [e]
    exact C.christoffel_symm x
  · intro eq
    have e := congrFun (congrFun eq (Sum.inl 0)) (Sum.inr 0)
    unfold G at e
    rw [ricci_project (fun i j k => (smooth_christoffel h x hx i j k).differentiableAt one_ne_zero)
      (fun i => (hv x i).differentiableAt one_ne_zero)] at e
    simp [field, curl, V, SpaceTime.deriv_apply_self, SpaceTime.deriv_const_at] at e

end PhyslibElectromagnetism.Curved.Gravity.Palatini
