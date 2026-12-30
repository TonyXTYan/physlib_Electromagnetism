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
# A lifespan controlled by uniformly local Sobolev norms

In the simple-wave sector use the characteristic speed as the scalar
coordinate. Genuine nonlinearity ensures it is a local coordinate at
every state of finite rapidity. On the whole line a uniform bound on
the H² integrals on unit intervals controls the characteristic
Jacobian. The functions in these estimates are classical C² profiles.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

open MeasureTheory

variable {V : ℝ → ℝ} {a b K t δ : ℝ}

/-- Classical H² norm squared on [a,b], with a ≤ b. -/
def h2 (V : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in a..b, V x ^ 2 + _root_.deriv V x ^ 2 + _root_.deriv (_root_.deriv V) x ^ 2

/-- Uniformly local H² bound on all unit intervals. -/
def LocalH2 (V : ℝ → ℝ) (K : ℝ) := ∀ a, 2 * h2 V a (a+1) ≤ K ^ 2

private theorem pointwise {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (x : ℝ) :
    f x ^ 2 ≤ 2 * ∫ z in x..x+1, f z ^ 2 + _root_.deriv f z ^ 2 := by
  let g := fun z => f z ^ 2 + _root_.deriv f z ^ 2
  let d := fun z => -(2 * f z * _root_.deriv f z)
  have hf := h.continuous
  have hd := h.continuous_deriv (by decide)
  have hg : Continuous g := (hf.pow 2).add (hd.pow 2)
  have hc : Continuous d := ((continuous_const.mul hf).mul hd).neg
  have hx : x ≤ x+1 := by linarith
  have hh (y) (hy : y ∈ Icc x (x+1)) :
      f x ^ 2 ≤ f y ^ 2 + ∫ z in x..x+1, g z := by
    have h₁ : (∫ z in x..y, d z) = -(f y ^ 2) - -(f x ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -(f z^2))
        (fun z _ => ?_) (hc.intervalIntegrable _ _)
      convert ((h.differentiable (by decide) z).hasDerivAt.fun_pow 2).neg using 1
      norm_num [d]
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) hy.1
      (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun z _ => by
        unfold d g; linarith [sq_nonneg (f z + _root_.deriv f z)])
    have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable x y) (hg.intervalIntegrable y (x+1))
    have h₄ := intervalIntegral.integral_nonneg (f := g) (μ := volume) hy.2
      (fun z _ => by unfold g; positivity)
    linarith
  have h₅ := intervalIntegral.integral_mono_on (μ := volume) hx
    (intervalIntegrable_const (c := f x ^ 2))
    (((hf.pow 2).add (continuous_const (y := ∫ z in x..x+1, g z))).intervalIntegrable _ _) hh
  simp only [Pi.add_apply] at h₅
  rw [intervalIntegral.integral_add ((hf.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h₅
  have h₆ := intervalIntegral.integral_mono_on (μ := volume) hx
    ((hf.pow 2).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun z _ => le_add_of_nonneg_right (sq_nonneg _))
  change f x ^ 2 ≤ 2 * ∫ z in x..x+1, g z
  linarith

/-- One-dimensional Sobolev embedding on a unit interval, applied to
the first derivative. -/
theorem LocalH2.gradient (hb : LocalH2 V K) (hk : 0 ≤ K) (hv : ContDiff ℝ 2 V) (ξ : ℝ) :
    |_root_.deriv V ξ| ≤ K := by
  have hd : ContDiff ℝ 1 (_root_.deriv V) := hv.deriv'
  have h₁ := pointwise hd ξ
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) (by linarith : ξ ≤ ξ+1)
    (((hd.continuous.pow 2).add
      ((hd.continuous_deriv (by decide)).pow 2)).intervalIntegrable _ _)
    ((((hv.continuous.pow 2).add (hd.continuous.pow 2)).add
      ((hd.continuous_deriv (by decide)).pow 2)).intervalIntegrable _ _)
    (fun z _ => by simp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg (V z)])
  simp only [Pi.add_apply, Pi.pow_apply] at h₂
  have h₃ := hb ξ
  unfold h2 at h₃
  exact abs_le_of_sq_le_sq (by linarith) hk

/-- The uniformly local H² size alone gives a regular characteristic
strip around time zero. -/
theorem LocalH2.regular (hb : LocalH2 V K) (hk : 0 ≤ K) (hv : ContDiff ℝ 2 V)
    (ht : t ∈ Data.strip K) : Regular V t (1 - |t| * K) := by
  refine ⟨sub_pos.mpr ht, fun ξ => ?_⟩
  have hq := mul_le_mul_of_nonneg_left (hb.gradient hk hv ξ) (abs_nonneg t)
  rw [← abs_mul] at hq
  unfold jac
  linarith [(abs_le.mp hq).1]

/-- The initial characteristic speed inherits two continuous derivatives. -/
theorem Data.smooth (D : Data) (h : ContDiff ℝ 2 D.R) : ContDiff ℝ 2 D.V := by
  have he : D.V = fun r => sinh ((3 * D.R r + D.S)/4) / cosh ((3 * D.R r + D.S)/4) := by
    funext r
    exact tanh_eq_sinh_div_cosh _
  rw [he]
  have hh := ((((contDiff_const (c := (3:ℝ))).mul h).add (contDiff_const (c := D.S))).div_const 4)
  exact hh.sinh.div hh.cosh (fun _ => (cosh_pos _).ne')

/-- Classical existence on a common uniformly local H² lifespan for
simple waves in the genuinely nonlinear characteristic coordinate. -/
def Data.sobolev (D : Data) (L : Law) (h : ContDiff ℝ 2 D.R)
    (hk : 0 ≤ K) (hb : LocalH2 D.V K) : Classical L (strip K) :=
  D.classical L (h.of_le (by decide)) (fun _ ht => ⟨_, hb.regular hk (D.smooth h) ht⟩)


end PhyslibElectromagnetism.Curved.Fast
