/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volterra series on null rectangles

In tortoise distance x put u = Δt − Δx and v = Δt + Δx, relative
to a source at x = a. For a continuous bounded radial wave potential
V we solve Rᵤᵥ = −V(x) R/4 with R = 1 on each null edge. The ordered
u integrations give a factorial, sufficient for convergence on every
finite rectangle. Joint continuity includes the source parameter.
Oriented integrals extend R smoothly through the characteristic edges
to the extent permitted by V. Retardation is imposed separately.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open Filter Set MeasureTheory
open scoped Topology

/-- Source tortoise distance and the two null displacements. -/
abbrev Point := ℝ × ℝ × ℝ

/-- The sign and factor follow from ∂ₜ² − ∂ₓ² = 4 ∂ᵤ∂ᵥ. -/
def coefficient (V : ℝ → ℝ) (x : Point) := -V (x.1 + (x.2.2 - x.2.1)/2) / 4

/-- A single oriented Volterra integral with the potential included. -/
def step (V : ℝ → ℝ) (F : Point → ℝ) (x : Point) :=
  ∫ s in (0 : ℝ)..x.2.1, ∫ t in (0 : ℝ)..x.2.2,
    coefficient V (x.1,s,t) * F (x.1,s,t)

/-- Ordered interaction terms. The zeroth term is free propagation. -/
def term (V : ℝ → ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 1
  | n+1 => step V (term V n)

/-- Riemann function for the reduced radial wave operator. -/
def riemann (V : ℝ → ℝ) (x : Point) := ∑' n, term V n x

variable {V : ℝ → ℝ} {C u v : ℝ} {F : Point → ℝ}

/-- Continuity of the coefficient in both endpoints. -/
theorem coefficient_continuous (hv : Continuous V) : Continuous (coefficient V) :=
  ((hv.comp (continuous_fst.add ((continuous_snd.snd.sub continuous_snd.fst).div_const 2))).neg).div_const 4

/-- Joint continuity of a primitive along the v coordinate. -/
theorem primitive_continuous (hf : Continuous F) :
    Continuous (fun x : Point => ∫ t in (0 : ℝ)..x.2.2, F (x.1,x.2.1,t)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x : Point => fun t => F (x.1,x.2.1,t)) _ continuous_snd.snd
  exact hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))

/-- The Volterra operator preserves joint continuity. -/
theorem step_continuous (hv : Continuous V) (hf : Continuous F) : Continuous (step V F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x : Point => fun s => ∫ t in (0 : ℝ)..x.2.2,
      coefficient V (x.1,s,t) * F (x.1,s,t)) _ continuous_snd.fst
  exact (primitive_continuous ((coefficient_continuous hv).mul hf)).comp
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd))

/-- Every term is continuous even before selecting the causal quadrant. -/
theorem term_continuous (hv : Continuous V) (n : ℕ) : Continuous (term V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact step_continuous hv ih

private theorem power_pos {f : ℝ → ℝ} {A : ℝ} {n : ℕ} (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc 0 u, ‖f s‖ ≤ A * s^n) :
    ‖∫ s in (0 : ℝ)..u, f s‖ ≤ A * (u ^ (n+1) / (n+1)) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le (f := f)
    (μ := volume) (g := fun s => A * s^n) hu
    (Eventually.of_forall fun s hs => h s (Ioc_subset_Icc_self hs))
    ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_const_mul, integral_pow, zero_pow
    (Nat.succ_ne_zero n), sub_zero] using he

private theorem power {f : ℝ → ℝ} {A : ℝ} {n : ℕ}
    (h : ∀ s ∈ uIcc 0 u, ‖f s‖ ≤ A * |s|^n) :
    ‖∫ s in (0 : ℝ)..u, f s‖ ≤ A * (|u| ^ (n+1) / (n+1)) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    rw [uIcc_of_le hu] at h
    exact power_pos hu fun s hs => by simpa [abs_of_nonneg hs.1] using h s hs
  · rw [uIcc_of_ge hu] at h
    have e := power_pos (A := A) (n := n) (f := fun s => f (-s))
      (neg_nonneg.mpr hu) (by
        intro s hs
        simpa [abs_of_nonneg hs.1] using h (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩)
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
      intervalIntegral.integral_symm, norm_neg] at e
    rwa [abs_of_nonpos hu]

/-- Absolute values on either orientation of a characteristic segment. -/
theorem abs_segment {s : ℝ} (hs : s ∈ uIcc 0 u) : |s| ≤ |u| := by
  rcases le_total 0 u with hu | hu
  · rw [uIcc_of_le hu] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg hu]
    exact hs.2
  · rw [uIcc_of_ge hu] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos hu]
    exact neg_le_neg hs.1

/-- A physical upper bound on |V|/4 controls the whole kernel. -/
def Bounded (V : ℝ → ℝ) (C : ℝ) := 0 ≤ C ∧ ∀ x, ‖V x‖ ≤ 4*C

/-- The coefficient inherits the factor of one fourth. -/
theorem coefficient_bound (h : Bounded V C) (x : Point) : ‖coefficient V x‖ ≤ C := by
  simp only [coefficient, norm_div, norm_neg, Real.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by rw [mul_comm]; apply h.2)

/-- Factorial majorant valid for arbitrarily large displacements. -/
theorem estimate (h : Bounded V C) (n : ℕ) (a u v : ℝ) :
    ‖term V n (a,u,v)‖ ≤ (C * |v|)^n / n.factorial * |u|^n := by
  have hc := h.1
  induction n generalizing u v with
  | zero => simp [term]
  | succ n ih =>
    let A := (C * |v|)^(n+1) / n.factorial
    have he : (C * |v|)^(n+1) / ((n+1).factorial : ℝ) * |u|^(n+1) =
        A * (|u|^(n+1) / ((n:ℝ)+1)) := by
      unfold A
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [he, term, step]
    apply power
    intro s _
    have hi (t : ℝ) (ht : t ∈ uIoc 0 v) :
        ‖coefficient V (a,s,t) * term V n (a,s,t)‖ ≤
          C * ((C * |v|)^n / n.factorial * |s|^n) := by
      rw [norm_mul]
      apply mul_le_mul (coefficient_bound h _) _ (norm_nonneg _) hc
      apply (ih s t).trans
      have ht' := abs_segment (uIoc_subset_uIcc ht)
      gcongr
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hi).trans
    dsimp [A]
    rw [sub_zero, pow_succ]
    exact le_of_eq (by ring)


/-- Majorant uniform on the entire rectangle and in source location. -/
theorem uniform_estimate (h : Bounded V C) (n : ℕ) {x : Point}
    (hu : |x.2.1| ≤ u) (hv : |x.2.2| ≤ v) :
    ‖term V n x‖ ≤ (C * v * u)^n / n.factorial := by
  apply (estimate h n x.1 x.2.1 x.2.2).trans
  have h₀ := h.1
  have h₁ := (abs_nonneg _).trans hu
  have h₂ := (abs_nonneg _).trans hv
  rw [mul_pow (C * v), mul_div_right_comm]
  gcongr

/-- The series converges absolutely at all finite displacements. -/
theorem summable (h : Bounded V C) (x : Point) : Summable (fun n => term V n x) :=
  .of_norm_bounded (Real.summable_pow_div_factorial (C * |x.2.2| * |x.2.1|))
    (fun n => uniform_estimate h n le_rfl le_rfl)

/-- Joint continuity in source location and the two characteristic offsets. -/
theorem riemann_continuous (hv : Continuous V) (h : Bounded V C) : Continuous (riemann V) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a, ha⟩ := exists_gt |x.2.1|
  obtain ⟨b, hb⟩ := exists_gt |x.2.2|
  let S : Set Point := {y | |y.2.1| ≤ a ∧ |y.2.2| ≤ b}
  have hn : S ∈ 𝓝 x := by
    filter_upwards [continuous_snd.fst.abs.continuousAt.eventually (gt_mem_nhds ha),
      continuous_snd.snd.abs.continuousAt.eventually (gt_mem_nhds hb)] with y hy hz
    exact ⟨hy.le, hz.le⟩
  apply ContinuousOn.continuousAt _ hn
  exact continuousOn_tsum (f := term V) (fun n => (term_continuous hv n).continuousOn)
    (Real.summable_pow_div_factorial (C*b*a)) (fun n y hy => uniform_estimate h n hy.1 hy.2)

end PhyslibElectromagnetism.Curved.NullGreen
