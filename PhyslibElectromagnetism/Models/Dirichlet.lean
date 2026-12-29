/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Electrostatic Dirichlet data

For a planar stack use absolute permittivities and SI lengths. For a square
mesh in a uniform dielectric the stencil is four times the centre minus
its neighbours, with right side h²ρ/ε in volts. An electrode is a fixed
node. The finite index type includes the outer boundary.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Dirichlet

/-- Boundary voltages determine the first displacement uniquely. W is the
sum of width/ε, B its weighted sum of cumulative free sheet charges per
area. Layer i has displacement D plus its cumulative charge. -/
theorem stack (W B left right D : ℝ) (hw : 0 < W) :
    W*D+B = left-right ↔ D = (left-right-B)/W := by
  rw [eq_div_iff hw.ne']
  constructor <;> intro h <;> linarith

/-- Signed field energy per area difference under a change d in the
first displacement, for one layer of weight w and initial displacement D. -/
theorem layer_energy (w D d : ℝ) :
    w*(D+d)^2/2 - w*D^2/2 = d*(w*D) + w*d^2/2 := by ring

/-- A positive comparison function for columns 0 through N. -/
def barrier (N x : ℝ) := 1+x*(N-x)/2

/-- Its two vertical neighbours have the same value, leaving unit stencil. -/
theorem barrier_stencil (N x : ℝ) :
    4*barrier N x - (barrier N (x-1)+barrier N (x+1)+barrier N x+barrier N x) = 1 := by
  unfold barrier
  ring

/-- A posteriori absolute error bound and uniqueness at zero residual.
Take e to be the difference from any exact discrete solution, zero on
fixed nodes. At each remaining node require the four neighbours and a
unit-stencil positive barrier w (e.g. barrier N x). The zero function
with zero data is an example. No continuum truncation error is included. -/
theorem residual_bound {I : Type} [Fintype I] (e w : I → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (hw : ∀ i, 0 < w i)
    (rows : ∀ i, e i = 0 ∨ ∃ a b c d : I,
      4*w i - (w a+w b+w c+w d) = 1 ∧
      |4*e i - (e a+e b+e c+e d)| ≤ δ) (j : I) :
    |e j| ≤ δ*w j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |e k|/w k)
    ⟨j, Finset.mem_univ j⟩
  let M := |e i|/w i
  have bound (k : I) : |e k| ≤ M*w k :=
    (div_le_iff₀ (hw k)).mp (hi k (Finset.mem_univ k))
  suffices M ≤ δ from (bound j).trans (mul_le_mul_of_nonneg_right this (hw j).le)
  have eq : M*w i = |e i| := div_mul_cancel₀ _ (hw i).ne'
  rcases rows i with h | ⟨a,b,c,d,hb,hr⟩
  · simpa [M,h] using hd
  have hm := congrArg (fun z => M*z) hb
  rw [abs_le] at hr
  have ha := abs_le.mp (bound a)
  have hh := abs_le.mp (bound b)
  have hc := abs_le.mp (bound c)
  have hd' := abs_le.mp (bound d)
  rcases le_total 0 (e i) with h|h
  · rw [abs_of_nonneg h] at eq
    linarith
  · rw [abs_of_nonpos h] at eq
    linarith

end PhyslibElectromagnetism.Dirichlet
