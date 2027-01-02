/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastRays
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Nonlinear simple waves in the full transverse current equations

One invariant is prescribed as a constant S₀ and the other is arbitrary
differentiable data R₀ > S₀. The speed varies with R₀. The solution
has the exact Jacobian denominator 1 + t V′ and propagates inside the
light cone. Slopes bounded initially give a common time interval for
existence, and rarefactive data give all future times.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

variable {t x a b c d δ : ℝ} {f g : Profile}

/-- Reconstruct rapidity and the density coordinate from an ordered
pair of Riemann invariants. -/
def reconstruct (f g : Profile) (h : ∀ t x, g t x < f t x) : Flow where
  y t x := (f t x + g t x)/2
  q t x := (f t x - g t x)/4
  positive t x := div_pos (sub_pos.mpr (h t x)) (by norm_num)

/-- Reconstruction preserves the right invariant. -/
@[simp] theorem right_eq (h : ∀ t x, g t x < f t x) (t x : ℝ) :
    (reconstruct f g h).R t x = f t x := by
  unfold Flow.R reconstruct
  ring

/-- Reconstruction preserves the left invariant. -/
@[simp] theorem left_eq (h : ∀ t x, g t x < f t x) (t x : ℝ) :
    (reconstruct f g h).S t x = g t x := by
  unfold Flow.S reconstruct
  ring

/-- Every ordered solution of the diagonal system satisfies the
physical conservation laws of the conducting fluid and field. -/
theorem reconstruct_solves (L : Law) (h : ∀ t x, g t x < f t x)
    (hf : Jet f t x a b) (hg : Jet g t x c d)
    (hr : a + speed (f t x) (g t x) * b = 0)
    (hs : c + speed (g t x) (f t x) * d = 0) :
    Solves L (reconstruct f g h) t x := by
  have hy : Jet (reconstruct f g h).y t x ((a+c)/2) ((b+d)/2) := by
    intro u v s i j hu hv du dv
    convert ((hf hu hv du dv).fun_add (hg hu hv du dv)).div_const 2 using 1
    · rfl
    ring
  have hq : Jet (reconstruct f g h).q t x ((a-c)/4) ((b-d)/4) := by
    intro u v s i j hu hv du dv
    convert ((hf hu hv du dv).fun_sub (hg hu hv du dv)).div_const 4 using 1
    · rfl
    ring
  refine ⟨⟨_, _, _, _, hy, hq⟩, (transport_iff L hy hq).mpr ?_⟩
  rw [right_eq, left_eq]
  constructor <;> linarith

/-- Initial data for a finite-amplitude right simple wave. -/
structure Data where
  R : ℝ → ℝ
  S : ℝ
  diff : Differentiable ℝ R
  gap : ∀ x, S < R x

namespace Data

/-- Initial characteristic velocity. -/
def V (D : Data) (ξ : ℝ) := speed (D.R ξ) D.S

/-- Speed gradient with respect to the initial label. -/
theorem gradient (D : Data) (ξ : ℝ) :
    HasDerivAt D.V ((3 / (4 * cosh ((3 * D.R ξ + D.S)/4)^2)) *
      _root_.deriv D.R ξ) ξ :=
  (nonlinear (D.R ξ) D.S).1.comp ξ (D.diff ξ).hasDerivAt

/-- Causality of the initial velocity profile. -/
theorem causal (D : Data) : Causal D.V :=
  ⟨fun x => (D.gradient x).differentiableAt, fun _ => subluminal _ _⟩

/-- Right invariant propagated along the nonlinear characteristics. -/
def wave (D : Data) (t x : ℝ) := D.R (foot D.V t x)

/-- All values retain strict separation from vacuum. -/
theorem order (D : Data) (t x : ℝ) : D.S < D.wave t x := D.gap _

/-- The reconstructed physical solution. Its equations are established
on regular slices, with no continuation claimed after shocks. -/
def flow (D : Data) :=
  reconstruct D.wave (fun _ _ => D.S) D.order

/-- Values of both invariants at the initial time. -/
theorem initial (D : Data) (x : ℝ) : D.flow.R 0 x = D.R x ∧ D.flow.S 0 x = D.S := by
  have he : foot D.V 0 x = x := by simpa [ray] using D.causal.hit 0 x
  rw [flow, right_eq, left_eq]
  simp [wave, he]

/-- On each regular slice the invariant values are transported unchanged. -/
theorem travels (D : Data) (hr : Regular D.V t δ) (ξ : ℝ) :
    D.flow.R t (ray D.V t ξ) = D.R ξ ∧ D.flow.S t (ray D.V t ξ) = D.S := by
  rw [flow, right_eq, left_eq]
  simp [wave, D.causal.back hr]

/-- Exact spatial derivative, including nonlinear steepening. -/
def slope (D : Data) (t x : ℝ) :=
  _root_.deriv D.R (foot D.V t x) / jac D.V t (foot D.V t x)

/-- Both first derivatives and the transport equation follow by
differentiating the inverse characteristic map. -/
theorem wave_jet (D : Data) (hr : Regular D.V t δ) (x : ℝ) :
    Jet D.wave t x (-speed (D.wave t x) D.S * D.slope t x) (D.slope t x) := by
  intro u v s i j hu hv du dv
  subst t x
  have hh := D.causal.jet hr (v s) rfl rfl du dv
  convert (D.diff _).hasDerivAt.comp s hh using 1
  · rfl
  unfold wave slope
  change -D.V _ * _ * _ + _ = _
  ring

/-- The nonlinear simple wave satisfies all physical current equations. -/
theorem solves (D : Data) (L : Law) (hr : Regular D.V t δ) (x : ℝ) :
    Solves L D.flow t x := by
  refine reconstruct_solves L _ (D.wave_jet hr x) (c := 0) (d := 0) ?_ (by ring) (by ring)
  intro u v s i j hu hv du dv
  simpa using hasDerivAt_const s D.S

/-- Nondecreasing initial data produce a global future solution. -/
theorem rarefaction (D : Data) (h : Monotone D.R) (ht : 0 ≤ t) :
    Regular D.V t 1 := by
  refine ⟨one_pos, fun ξ => ?_⟩
  rw [jac, (D.gradient ξ).deriv]
  exact le_add_of_nonneg_right
    (mul_nonneg ht (mul_nonneg (nonlinear _ _).2.le h.deriv_nonneg))

/-- A uniform lifespan controlled solely by the derivative of the
initial invariant. -/
theorem lifespan (D : Data) {K : ℝ} (h : ∀ ξ, |_root_.deriv D.R ξ| ≤ K)
    (ht : |t| * K < 1) : Regular D.V t (1 - |t| * K) := by
  refine ⟨sub_pos.mpr ht, fun ξ => ?_⟩
  have ha := (nonlinear (D.R ξ) D.S).2
  have hb : 3 / (4 * cosh ((3 * D.R ξ + D.S)/4)^2) ≤ 1 := by
    have hc := one_le_cosh ((3 * D.R ξ + D.S)/4)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hv : |_root_.deriv D.V ξ| ≤ K := by
    rw [(D.gradient ξ).deriv, abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (h ξ)
  have hz : |t * _root_.deriv D.V ξ| ≤ |t| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  unfold jac
  linarith [(abs_le.mp hz).1]

end Data


end PhyslibElectromagnetism.Curved.Fast
