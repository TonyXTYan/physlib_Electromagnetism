/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ActionRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Einstein–Maxwell stationarity for compact tests

We integrate the Einstein–Hilbert and Maxwell densities over any compact
region containing the supports of the tests. The electromagnetic two-form
is held fixed in this variation. The separate potential variation is
proved in Curved.Action. A compactness argument justifies differentiation
under the integral, including the inverse determinant. The fundamental
lemma and polarisation of rank-one tests then recover all sixteen entries.

This is the first-order formulation evaluated at the Levi-Civita
connection of Physlib's chart. We establish stationarity under arbitrary
connection perturbations there. No uniqueness statement about stationary
connections is made.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open GeneralRelativity MeasureTheory Finset
open scoped SpaceTime Topology ContDiff

/-- The actual density at parameter s. The metric direction is u v ⊗ v
and the connection perturbation is an independent array L. -/
def density (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (v : Form) (u : SpaceTime 3 → ℝ) (L : Connection) (s : ℝ) (x : SpaceTime 3) :=
  coupled Λ (metricPath (C.ginvComp x) v (u x) s) (ricci (C.christoffel + s • L) x) (F x)

/-- Local action over K, with the volume factor included in the density. -/
def action (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (K : Set (SpaceTime 3)) (v : Form) (u : SpaceTime 3 → ℝ) (L : Connection) (s : ℝ) :=
  ∫ x in K, density C Λ F v u L s x

/-- Stationarity at the Levi-Civita connection under compactly
supported simultaneous variations of the inverse metric and connection. -/
def stationary (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (U : Set (SpaceTime 3)) : Prop :=
  ∀ K v u L, Test U K u L → HasDerivAt (action C Λ F K v u L) 0 0

variable {C : CoordinateMetric 3} {F : SpaceTime 3 → Tensor}
  {U K : Set (SpaceTime 3)} {u : SpaceTime 3 → ℝ} {L : Connection}
  {W : Set (ℝ × SpaceTime 3)}

private theorem fixed {a : SpaceTime 3 → ℝ}
    (hs : ∀ z ∈ W, z.2 ∈ U) (h : ContinuousOn a U) :
    Parametric W (fun _ => a) :=
  Parametric.fixed (h.comp continuous_snd.continuousOn (fun _ hz => hs _ hz))

private theorem congr_param {f g : ℝ → SpaceTime 3 → ℝ}
    (p : Parametric W f) (eq : ∀ z ∈ W, ∀ s, g s z.2 = f s z.2) :
    Parametric W g := by
  refine ⟨p.value.congr (fun z hz => eq z hz _), ?_, p.slope.congr ?_⟩
  · intro z hz
    simp_rw [eq z hz]
    exact p.diff z hz
  · intro z hz
    simp_rw [eq z hz]

private theorem det_param {B : ℝ → SpaceTime 3 → Tensor}
    (h : ∀ i j, Parametric W (fun s x => B s x i j)) :
    Parametric W (fun s x => (Matrix.of (B s x)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Parametric.sum _ fun σ => (Parametric.const _).mul
    (Parametric.prod _ fun i => h (σ i) i)

private theorem metric_param (h : Patch C F U) (t : Test U K u L)
    (hs : ∀ z ∈ W, z.2 ∈ U) (v : Form) (i j : Idx) :
    Parametric W (fun s x => metricPath (C.ginvComp x) v (u x) s i j) := by
  have hi : ContinuousOn (fun y => C.ginvComp y i j) U :=
    fun y hy => ((h.regular y hy).diff_inv i j).continuousAt.continuousWithinAt
  exact (fixed hs hi).add ((Parametric.parameter.mul
    (fixed hs t.scalar.continuous.continuousOn)).mul (Parametric.const _))

private theorem ricci_param (h : Patch C F U) (t : Test U K u L)
    (hs : ∀ z ∈ W, z.2 ∈ U) (i j : Idx) :
    Parametric W (fun s x => ricci (C.christoffel + s • L) x i j) := by
  have cg (a b c : Idx) : ContinuousOn (fun x => C.christoffel x a b c) U :=
    fun y hy => ((h.regular y hy).smooth_connection a b c).continuousAt.continuousWithinAt
  have pg (a b c : Idx) :
      Parametric W (fun s y => (C.christoffel + s • L) y a b c) :=
    (fixed hs (cg a b c)).add
      (Parametric.parameter.mul (fixed hs (t.perturb a b c).continuous.continuousOn))
  have pd (k a b c : Idx) : Parametric W (fun s x =>
      ∂_ k (fun y => (C.christoffel + s • L) y a b c) x) := by
    have h₁ : ContinuousOn (∂_ k (fun y => C.christoffel y a b c)) U := fun y hy =>
      (((h.regular y hy).smooth_connection a b c).continuousAt_fderiv one_ne_zero
        |>.clm_apply continuousAt_const).continuousWithinAt
    have h₂ : Continuous (∂_ k (fun y => L y a b c)) :=
      ((t.perturb a b c).continuous_fderiv one_ne_zero).clm_apply continuous_const
    apply congr_param ((fixed hs h₁).add (Parametric.parameter.mul (fixed hs h₂.continuousOn)))
    intro z hz s
    have d := ((h.regular _ (hs _ hz)).smooth_connection a b c).differentiableAt one_ne_zero
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [SpaceTime.deriv_add_at k d ((t.diff z.2 a b c).const_mul s),
      SpaceTime.deriv_const_mul_at k s (t.diff z.2 a b c)]
  unfold ricci riemannOfConnectionComp
  exact Parametric.sum _ fun k => ((pd k k j i).sub (pd j k k i)).add
    (Parametric.sum _ fun a =>
      ((pg k k a).mul (pg a j i)).sub ((pg k j a).mul (pg a k i)))

private theorem smooth_density (h : Patch C F U) (t : Test U K u L)
    (Λ : ℝ) (v : Form) (hs : ∀ z ∈ W, z.2 ∈ U)
    (hd : ∀ z ∈ W, (Matrix.of (metricPath (C.ginvComp z.2) v (u z.2) z.1)).det < 0) :
    Parametric W (density C Λ F v u L) := by
  have g := metric_param h t hs v
  have d := det_param (B := fun s x => metricPath (C.ginvComp x) v (u x) s) g
  have w : Parametric W (fun s x => measureFactor (metricPath (C.ginvComp x) v (u x) s)) := by
    have n := (Parametric.const 0).sub d
    simp only [zero_sub] at n
    exact (n.sqrt (fun z hz => neg_pos.mpr (hd z hz))).inv
      (fun z hz => (Real.sqrt_pos.mpr (neg_pos.mpr (hd z hz))).ne')
  have f (i j : Idx) := fixed hs (h.field i j)
  have q : Parametric W (fun s x =>
      invariant (metricPath (C.ginvComp x) v (u x) s) (F x)) := by
    unfold invariant raise
    exact Parametric.sum _ fun i => Parametric.sum _ fun j =>
      (f i j).mul (Parametric.sum _ fun a => Parametric.sum _ fun b =>
        ((g i a).mul (g j b)).mul (f a b))
  have r : Parametric W (fun s x => pair (metricPath (C.ginvComp x) v (u x) s)
      (ricci (C.christoffel + s • L) x)) := by
    unfold pair
    exact Parametric.sum _ fun i => Parametric.sum _ fun j =>
      (g i j).mul (ricci_param h t hs i j)
  exact ((w.mul (r.sub (Parametric.const (2*Λ)))).div_const (16*Real.pi)).add
    (w.mul ((Parametric.const 0).sub (q.div_const (16*Real.pi))))

/-- A common regular parameter interval exists on every compact test
region. No smallness of the direction or global lower determinant bound
is needed. -/
theorem density_neighbourhood (h : Patch C F U) (t : Test U K u L)
    (Λ : ℝ) (v : Form) :
    ∃ W : Set (ℝ × SpaceTime 3), IsOpen W ∧ (∀ x ∈ K, ((0 : ℝ), x) ∈ W) ∧
      Parametric W (density C Λ F v u L) := by
  let d (s : ℝ) (x : SpaceTime 3) := (Matrix.of (metricPath (C.ginvComp x) v (u x) s)).det
  let V : Set (ℝ × SpaceTime 3) := {z | z.2 ∈ U}
  have hv : IsOpen V := h.isOpen.preimage continuous_snd
  have hd : Parametric V d := det_param
    (B := fun s x => metricPath (C.ginvComp x) v (u x) s) (metric_param h t (fun _ hz => hz) v)
  let W : Set (ℝ × SpaceTime 3) := {z | z ∈ V ∧ d z.1 z.2 < 0}
  refine ⟨W, isOpen_iff_mem_nhds.mpr ?_, ?_,
    smooth_density h t Λ v (fun _ hz => hz.1) (fun _ hz => hz.2)⟩
  · intro z hz
    have hg := (hd.value.continuousAt (hv.mem_nhds hz.1)).eventually (gt_mem_nhds hz.2)
    exact Filter.inter_mem (hv.mem_nhds hz.1) hg
  · intro y hy
    have e : metricPath (C.ginvComp y) v (u y) 0 = C.ginvComp y := by
      funext i j
      simp [metricPath]
    exact ⟨t.inside hy, by simp only [d, e]; exact (h.regular y (t.inside hy)).negative⟩

private theorem continuous_bulk (h : Patch C F U) (Λ : ℝ) (v : Form) :
    ContinuousOn (fun x => weight C x * quadratic v (residual C Λ F x)) U := by
  have w : ContinuousOn (weight C) U :=
    fun x hx => (h.regular x hx).diff_weight.continuousAt.continuousWithinAt
  have g (i j : Idx) : ContinuousOn (fun x => C.gComp x i j) U :=
    fun x hx => ((h.regular x hx).diff_g i j).continuousAt.continuousWithinAt
  have b (i j : Idx) : ContinuousOn (fun x => C.ginvComp x i j) U :=
    fun x hx => ((h.regular x hx).diff_inv i j).continuousAt.continuousWithinAt
  have r (i j : Idx) : ContinuousOn (fun x => C.ricciComp x i j) U :=
    fun x hx => ((h.regular x hx).continuous_ricci i j).continuousWithinAt
  have rs : ContinuousOn C.ricciScalar U := continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (b i j).mul (r i j)
  have q : ContinuousOn (fun x => invariant (C.ginvComp x) (F x)) U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (h.field i j).mul (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun l _ =>
        ((b i a).mul (b j l)).mul (h.field a l))
  have st (i j : Idx) : ContinuousOn (fun x => stress (C.gComp x) (C.ginvComp x) (F x) i j) U :=
    ((continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun l _ =>
      ((h.field i a).mul (b a l)).mul (h.field j l)).sub (((g i j).mul q).div_const _)).div_const _
  exact w.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((((r i j).sub ((continuousOn_const.mul rs).mul (g i j))).add
      (continuousOn_const.mul (g i j))).sub (continuousOn_const.mul (st i j))))

/-- First variation of the integrated Einstein–Hilbert and Maxwell
action. The connection term disappears by the compact support argument.
The sign and factor 8π in the remaining bulk term come from the two
densities, independently of any Einstein equation. -/
theorem variation (h : Patch C F U) (t : Test U K u L) (Λ : ℝ) (v : Form) :
    HasDerivAt (action C Λ F K v u L)
      ((∫ x, u x * (weight C x * quadratic v (residual C Λ F x))) / (16 * Real.pi)) 0 := by
  let c : ℝ := 16 * Real.pi
  have nc : c ≠ 0 := by unfold c; positivity
  let b (x : SpaceTime 3) := u x * (weight C x * quadratic v (residual C Λ F x))
  let d (x : SpaceTime 3) := (b x + surface C L x) / c
  obtain ⟨W,hw,hk,hp⟩ := density_neighbourhood h t Λ v
  have hd (x : SpaceTime 3) (hx : x ∈ K) :
      HasDerivAt (fun s => density C Λ F v u L s x) (d x) 0 := by
    simpa only [density, d, b, c, mul_assoc] using
      coupled_variation (h.regular x (t.inside hx)) Λ F (h.skew x (t.inside hx))
        v (u x) (t.diff x)
  apply (hp.integral hw t.compact hk hd).congr_deriv
  have hc : ContinuousOn d K := by
    have ha : ContinuousOn (fun x : SpaceTime 3 => ((0 : ℝ), x)) K :=
      continuousOn_const.prodMk continuousOn_id
    apply (hp.slope.comp ha (fun y hy => hk y hy)).congr
    exact fun x hx => (hd x hx).deriv.symm
  have hb : ContinuousOn b K :=
    t.scalar.continuous.continuousOn.mul ((continuous_bulk h Λ v).mono t.inside)
  have hs : ContinuousOn (surface C L) K := by
    apply ((hc.mul (continuousOn_const (c := c))).sub hb).congr
    intro x _
    simp [d, nc]
  have hz (x : SpaceTime 3) (hx : x ∉ K) : b x = 0 := by
    simp [b, image_eq_zero_of_notMem_tsupport (mt (@t.support x) hx)]
  change (∫ x in K, (b x + surface C L x) / c) = (∫ x, b x) / c
  rw [integral_div, integral_add (hb.integrableOn_compact t.compact)
    (hs.integrableOn_compact t.compact), surface_integral h t, add_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

private theorem symmetric {x : SpaceTime 3} (h : Regular C x) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (i j : Idx) : residual C Λ F x i j = residual C Λ F x j i := by
  have e : (∑ a, ∑ b, F x i a * C.ginvComp x a b * F x j b) =
      ∑ a, ∑ b, F x j a * C.ginvComp x a b * F x i b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [C.ginvComp_symm h.mem b a]
      ring
  unfold residual geometry stress
  rw [e, C.gComp_symm x i j, C.einsteinComp_symm h.interior h.smooth i j]

/-- Polarisation recovers every component of a symmetric tensor from
its rank-one tests, including the off-diagonal entries. -/
theorem quadratic_ext {A : Tensor} (hs : ∀ i j, A i j = A j i)
    (hq : ∀ v, quadratic v A = 0) (i j : Idx) : A i j = 0 := by
  let e (i a : Idx) := if a = i then (1 : ℝ) else 0
  have cross (i j : Idx) : (∑ a, ∑ b, e i a * e j b * A a b) = A i j := by
    rw [sum_eq_single i, sum_eq_single j]
    · simp [e]
    · intro b _ hb
      simp [e, hb]
    · simp
    · intro a _ ha
      simp [e, ha]
    · simp
  have p := hq (e i + e j)
  simp only [quadratic, Pi.add_apply, add_mul, mul_add, sum_add_distrib, cross] at p
  have di : A i i = 0 := (cross i i).symm.trans (hq (e i))
  have dj : A j j = 0 := (cross j j).symm.trans (hq (e j))
  linarith only [p, di, dj, hs i j]

/-- On every regular patch stationarity under the compact metric
and connection tests is equivalent to G + Λg = 8π T. The forward
implication uses arbitrary smooth scalar test functions in the open
patch. The converse includes every compact C¹ connection perturbation. -/
theorem stationary_iff (h : Patch C F U) (Λ : ℝ) :
    stationary C Λ F U ↔ ∀ x ∈ U, ∀ i j,
      C.einsteinComp x i j + Λ * C.gComp x i j =
        8 * Real.pi * stress (C.gComp x) (C.ginvComp x) (F x) i j := by
  constructor
  · intro hs x hx i j
    apply sub_eq_zero.mp
    change residual C Λ F x i j = 0
    apply quadratic_ext (symmetric (h.regular x hx) Λ F)
    intro v
    have hc := continuous_bulk h Λ v
    have hv := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn (μ := volume) h.isOpen.measurableSet)
    have ha : ∀ᵐ y, y ∈ U → weight C y * quadratic v (residual C Λ F y) = 0 := by
      apply hv
      intro f hf hk hsub
      have test : Test U (tsupport f) f 0 :=
        ⟨hk, hsub, hf, Set.Subset.rfl, fun _ _ _ => contDiff_const,
          fun _ _ _ => by simp⟩
      have he := (variation h test Λ v).unique (hs _ v f 0 test)
      exact (div_eq_zero_iff.mp he).resolve_right (by positivity)
    have he := Measure.eqOn_open_of_ae_eq (ae_restrict_iff' h.isOpen.measurableSet |>.mpr ha)
      h.isOpen hc (continuousOn_const (c := (0 : ℝ))) hx
    exact (mul_eq_zero.mp he).resolve_left (h.regular x hx).positive.ne'
  · intro he K v u L t
    have hz (x : SpaceTime 3) : u x * (weight C x * quadratic v (residual C Λ F x)) = 0 := by
      by_cases hx : x ∈ U
      · simp [quadratic, residual, geometry, he x hx]
      · have ns : x ∉ tsupport u := fun hu => hx (t.inside (t.support hu))
        rw [image_eq_zero_of_notMem_tsupport ns, zero_mul]
    simpa only [hz, integral_zero, zero_div] using variation h t Λ v

end PhyslibElectromagnetism.Curved.Gravity
