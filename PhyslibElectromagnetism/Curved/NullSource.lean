/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullRiemann
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The retarded fundamental solution of a radial wave equation

For P = ∂ₜ² − ∂ₓ² + V(x), the retarded kernel is R/2 in the causal
quadrant and zero outside. The null-coordinate volume form is
dt dx = du dv / 2. Testing against Pφ therefore gives exactly φ at
the source. We integrate over any rectangle containing the source,
with vanishing outgoing boundary data on the test function. No value
at a single point is used as a model for a Dirac source.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open Filter Set MeasureTheory
open scoped Topology

/-- Retarded radial Green kernel. The source lies at (u,v) = (0,0).
The wavefront uses the interior trace convention. -/
def green (V : ℝ → ℝ) (a u v : ℝ) :=
  if 0 ≤ u ∧ 0 ≤ v then riemann V (a,u,v) / 2 else 0

/-- Test data with the indicated continuous mixed partial. Upper edges
can always be taken beyond the support of a compactly supported test. -/
structure Test (U W : ℝ) (φ φu φuv : ℝ × ℝ → ℝ) : Prop where
  value : Continuous φ
  first : Continuous φu
  mixed : Continuous φuv
  du : ∀ u v, HasDerivAt (fun s => φ (s,v)) (φu (u,v)) u
  dv : ∀ u v, HasDerivAt (fun t => φu (u,t)) (φuv (u,v)) v
  right : ∀ v, φ (U,v) = 0
  upper : ∀ u, φu (u,W) = 0

variable {V : ℝ → ℝ} {C U W L N : ℝ} {φ φu φuv : ℝ × ℝ → ℝ}

/-- No response before a signal can traverse the tortoise distance. -/
theorem causal (V : ℝ → ℝ) (a t x : ℝ) (h : t < |x-a|) :
    green V a (t-(x-a)) (t+(x-a)) = 0 := by
  apply ite_eq_right
  rintro ⟨hu,hv⟩
  exact h.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Both future fronts have jump height 1/2. -/
theorem front (hv : Continuous V) (h : Bounded V C) (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    green V a 0 s = 1/2 ∧ green V a s 0 = 1/2 := by
  simp [green, hs, (edges hv h a s).1, (edges hv h a s).2]

private theorem cutoff (f : ℝ → ℝ) (hl : L < 0) (hu : 0 ≤ U) :
    (∫ x in L..U, if 0 ≤ x then f x else 0) = ∫ x in (0 : ℝ)..U, f x := by
  rw [intervalIntegral.integral_of_le (hl.le.trans hu), intervalIntegral.integral_of_le hu]
  change (∫ x in Ioc L U, (Ici (0 : ℝ)).indicator f x) = _
  rw [setIntegral_indicator measurableSet_Ici,
    show Ioc L U ∩ Ici 0 = Icc 0 U from Set.ext fun _ =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hl.trans_le h.1, h.2⟩, h.1⟩⟩,
    integral_Icc_eq_integral_Ioc]

private theorem cut (f : ℝ → ℝ → ℝ) (hl : L < 0) (hn : N < 0)
    (hu : 0 ≤ U) (hw : 0 ≤ W) :
    (∫ s in L..U, ∫ t in N..W, if 0 ≤ s ∧ 0 ≤ t then f s t else 0) =
      ∫ s in (0 : ℝ)..U, ∫ t in (0 : ℝ)..W, f s t := by
  rw [← cutoff (fun s => ∫ t in (0 : ℝ)..W, f s t) hl hu]
  apply intervalIntegral.integral_congr
  intro s _
  by_cases hs : 0 ≤ s
  · simp only [hs, true_and, ite_true]
    exact cutoff (f s) hn hw
  · simp [hs]

private theorem sub {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (U W : ℝ) :
    (∫ s in (0 : ℝ)..U, ∫ t in (0 : ℝ)..W, f (s,t) - g (s,t)) =
    (∫ s in (0 : ℝ)..U, ∫ t in (0 : ℝ)..W, f (s,t)) -
    (∫ t in (0 : ℝ)..W, ∫ s in (0 : ℝ)..U, g (s,t)) := by
  have hc (F : ℝ × ℝ → ℝ) (h : Continuous F) :
      Continuous (fun s => ∫ t in (0 : ℝ)..W, F (s,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => F (s,t)) h _ _
  rw [← exchange (f := fun s t => g (s,t)) hg,
    ← intervalIntegral.integral_sub ((hc _ hf).intervalIntegrable _ _)
      ((hc _ hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  exact intervalIntegral.integral_sub
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

/-- Distributional normalisation, including the null-coordinate Jacobian.
The test may be nonzero on the incoming edges since the support of G
is restricted to the future of the source. -/
theorem weak (hv : Continuous V) (h : Bounded V C) (a : ℝ)
    (hl : L < 0) (hn : N < 0) (hu : 0 < U) (hw : 0 < W) (ht : Test U W φ φu φuv) :
    (∫ u in L..U, ∫ v in N..W,
      green V a u v * (4 * φuv (u,v) + V (a+(v-u)/2) * φ (u,v)) / 2) = φ (0,0) := by
  let f (x : ℝ × ℝ) := dv V (a,x) * φu x + riemann V (a,x) * φuv x
  let g (x : ℝ × ℝ) := density V (a,x) * φ x + dv V (a,x) * φu x
  have hd : Continuous (fun x : ℝ × ℝ => dv V (a,x)) :=
    (first_continuous hv h).2.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f := (hd.mul ht.first).add
    (((riemann_continuous hv h).comp (continuous_const.prodMk continuous_id)).mul ht.mixed)
  have hg : Continuous g := (((density_continuous hv h).comp
    (continuous_const.prodMk continuous_id)).mul ht.value).add (hd.mul ht.first)
  have he (s t : ℝ) :
      green V a s t * (4 * φuv (s,t) + V (a+(t-s)/2) * φ (s,t)) / 2 =
      if 0 ≤ s ∧ 0 ≤ t then f (s,t) - g (s,t) else 0 := by
    unfold green f g density coefficient
    split <;> ring
  have ea (s : ℝ) : (∫ t in (0 : ℝ)..W, f (s,t)) = -φu (s,0) := by
    have e (t : ℝ) : HasDerivAt (fun y => riemann V (a,s,y) * φu (s,y)) (f (s,t)) t :=
      (first hv h a s t).2.mul (ht.dv s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    rw [ht.upper, (edges hv h a s).2]
    ring
  have eb (t : ℝ) : (∫ s in (0 : ℝ)..U, g (s,t)) = 0 := by
    have e (s : ℝ) : HasDerivAt (fun y => dv V (a,y,t) * φ (y,t)) (g (s,t)) s :=
      (mixed hv h a s t).2.mul (ht.du s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => e s)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simp [ht.right, dv]
  simp_rw [he]
  rw [cut (fun s t => f (s,t) - g (s,t)) hl hn hu.le hw.le, sub hf hg]
  simp_rw [ea, eb]
  rw [intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ht.du s 0)
      ((ht.first.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
    ht.right, zero_sub, neg_neg]

end PhyslibElectromagnetism.Curved.NullGreen
