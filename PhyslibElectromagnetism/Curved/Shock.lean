/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weak balance at a planar discontinuity

Use τ = t, ξ = x − ct in a box −1 ≤ τ, ξ ≤ 1. On each side of ξ = 0
the density and flux are constant. Test the two terms of the conservation
law by iterated integration, taking each derivative in its own variable
first. This works for arbitrary C¹ tests vanishing on the outer boundary.
No value of the state on the interface is required.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Shock

/-- A density and its normal flux in the chosen inertial frame. -/
structure Current where
  density : ℝ
  flux : ℝ

/-- Flux relative to a front moving at speed c. -/
def Current.normal (J : Current) (c : ℝ) := J.flux - c * J.density

/-- Scalar tests with continuous first derivatives along each coordinate
line and zero trace on the outer boundary of the box. -/
structure Test where
  φ : ℝ → ℝ → ℝ
  time : ∀ x, ContDiff ℝ 1 (fun t => φ t x)
  space : ∀ t, ContDiff ℝ 1 (φ t)
  ends : ∀ x, φ (-1) x = 0 ∧ φ 1 x = 0
  sides : ∀ t, φ t (-1) = 0 ∧ φ t 1 = 0

/-- Weak divergence paired with a test function. The minus signs put
derivatives on the test. The two half boxes have a common trace at ξ = 0. -/
def pairing (c : ℝ) (L R : Current) (f : Test) : ℝ :=
  -(∫ x in (-1 : ℝ)..0, L.density * ∫ t in (-1 : ℝ)..1, deriv (fun s => f.φ s x) t) -
    (∫ x in (0 : ℝ)..1, R.density * ∫ t in (-1 : ℝ)..1, deriv (fun s => f.φ s x) t) -
    (∫ t in (-1 : ℝ)..1, L.normal c * ∫ x in (-1 : ℝ)..0, deriv (f.φ t) x) -
    (∫ t in (-1 : ℝ)..1, R.normal c * ∫ x in (0 : ℝ)..1, deriv (f.φ t) x)

private theorem fundamental {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (a b : ℝ) :
    (∫ x in a..b, deriv f x) = f b - f a :=
  intervalIntegral.integral_deriv_eq_sub (fun x _ => h.differentiable (by decide) x)
    ((h.continuous_deriv (by decide)).intervalIntegrable _ _)

/-- The weak divergence is a surface measure whose weight is the jump
of the normal flux. -/
theorem pairing_eq (c : ℝ) (L R : Current) (f : Test) :
    pairing c L R f = (R.normal c - L.normal c) * ∫ t in (-1 : ℝ)..1, f.φ t 0 := by
  have ht (x : ℝ) : (∫ t in (-1 : ℝ)..1, deriv (fun s => f.φ s x) t) = 0 := by
    rw [fundamental (f.time x), (f.ends x).1, (f.ends x).2, sub_zero]
  simp [pairing, ht, fun t => fundamental (f.space t), fun t => (f.sides t).1,
    fun t => (f.sides t).2, intervalIntegral.integral_const_mul]
  ring

/-- Conservation against all tests, including those meeting the interface. -/
def weak (c : ℝ) (L R : Current) := ∀ f, pairing c L R f = 0

/-- The distributional entropy production is nonnegative. -/
def production (c : ℝ) (L R : Current) :=
  ∀ f : Test, (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f.φ t x) → 0 ≤ pairing c L R f

private def probe : Test where
  φ t x := (1 - t^2)*(1 - x^2)
  time x := (contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const
  space t := contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))
  ends x := by norm_num
  sides t := by norm_num

private theorem probe_nn (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ probe.φ t x := by
  have h (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ 1 - y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
  exact mul_nonneg (h t ht) (h x hx)

private theorem probe_pos : 0 < ∫ t in (-1 : ℝ)..1, probe.φ t 0 :=
  intervalIntegral.integral_pos (by norm_num) (probe.time 0).continuous.continuousOn
    (fun t ht => probe_nn t ⟨ht.1.le, ht.2⟩ 0 (by norm_num))
    ⟨0, by norm_num, by norm_num [probe]⟩

/-- Rankine–Hugoniot condition with the sign fixed by ξ = x − ct. -/
theorem weak_iff (c : ℝ) (L R : Current) : weak c L R ↔ R.normal c = L.normal c := by
  constructor
  · intro h
    have he := h probe
    rw [pairing_eq] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right probe_pos.ne')
  · intro h f
    rw [pairing_eq, h, sub_self, zero_mul]

/-- The entropy inequality is exactly the oriented flux inequality. -/
theorem production_iff (c : ℝ) (L R : Current) :
    production c L R ↔ L.normal c ≤ R.normal c := by
  constructor
  · intro h
    have he := h probe probe_nn
    rw [pairing_eq] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he probe_pos)
  · intro h f hf
    rw [pairing_eq]
    exact mul_nonneg (sub_nonneg.mpr h) (intervalIntegral.integral_nonneg
      (by norm_num) fun t ht => hf t ht 0 (by norm_num))

end PhyslibElectromagnetism.Curved.Shock
