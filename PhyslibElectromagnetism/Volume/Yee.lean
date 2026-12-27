/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Work and stability for an adjoint pair of staggered curl updates

In the right-handed Maxwell convention the magnetic update subtracts
the forward electric curl. The electric update adds its adjoint. Real
inner products may include both quadratures of exp(+iωt) with opposite
Bloch phases at paired faces. Use mass-scaled fields with relative
permittivity and permeability absorbed in their square roots. In SI,
E and Z₀H are in V/m and the energy unit is ε₀ times cell volume / 2.

The dimensionless map A includes the time step. The X state at integer
times may also include electric polarisation and magnetic current, the
Y state at half times magnetic polarisation and electric current.
Sources, absorbing layers and damping enter as increments f and g.
Zero maps and a real scalar pair of matched couplings satisfy the
adjoint hypothesis. The discrete curl and any boundary closure used in
an application must satisfy this hypothesis separately.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Yee
open scoped InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Modified energy at a staggered pair of times. The mixed term matters
even for a plane wave in vacuum. -/
def energy (A : X → Y) (x : X) (y : Y) : ℝ :=
  ‖x‖^2 + ‖y‖^2 - ⟪A x, y⟫_ℝ

/-- Exact discrete work theorem for a magnetic half step followed by an
electric half step, with arbitrary external or dissipative increments. -/
theorem work (A : X → Y) (B : Y → X)
    (adj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (x x' f : X) (y y' g : Y)
    (faraday : y' - y = g - A x) (ampere : x' - x = f + B y') :
    energy A x' y' - energy A x y = ⟪x'+x, f⟫_ℝ + ⟪y'+y, g⟫_ℝ := by
  have hx : f = x' - x - B y' := by rw [ampere, add_sub_cancel_right]
  have hy : g = y' - y + A x := by rw [faraday, sub_add_cancel]
  rw [hx, hy]
  simp only [energy, inner_add_left, inner_add_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  simp only [← adj]
  rw [real_inner_comm x x', real_inner_comm y y', real_inner_comm (A x) y',
    real_inner_comm (A x) y]
  ring

/-- Passive increments do not increase modified energy. The zero-work
case includes lossless closed cavities and periodic supercells. -/
theorem passive (A : X → Y) (B : Y → X)
    (adj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (x x' f : X) (y y' g : Y)
    (faraday : y' - y = g - A x) (ampere : x' - x = f + B y')
    (hx : ⟪x'+x, f⟫_ℝ ≤ 0) (hy : ⟪y'+y, g⟫_ℝ ≤ 0) :
    energy A x' y' ≤ energy A x y := by
  rw [← sub_nonpos, work A B adj x x' f y y' g faraday ampere]
  exact add_nonpos hx hy

omit [InnerProductSpace ℝ X] in
/-- A uniform bound on the scaled coupling gives a quantitative lower
bound on energy. For s below two this controls both state norms. -/
theorem coercive (A : X → Y) (s : ℝ) (hs : 0 ≤ s)
    (bound : ∀ x, ‖A x‖ ≤ s*‖x‖) (x : X) (y : Y) :
    (1-s/2)*(‖x‖^2+‖y‖^2) ≤ energy A x y := by
  have h := (real_inner_le_norm (A x) y).trans
    (mul_le_mul_of_nonneg_right (bound x) (norm_nonneg y))
  unfold energy
  linarith only [h, mul_nonneg hs (sq_nonneg (‖x‖-‖y‖))]

omit [InnerProductSpace ℝ X] in
/-- With strict CFL margin the modified energy is positive for every
nonzero pair in the mass-scaled state. -/
theorem positive (A : X → Y) (s : ℝ) (hs : 0 ≤ s) (hc : s < 2)
    (bound : ∀ x, ‖A x‖ ≤ s*‖x‖) (x : X) (y : Y) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < energy A x y := by
  apply lt_of_lt_of_le _ (coercive A s hs bound x y)
  refine mul_pos (by linarith) ?_
  rcases hne with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))

/-- Three-dimensional transverse symbol. Its squared gain is the
difference-vector norm squared times the field norm squared, reduced
by the longitudinal projection. -/
theorem curl_symbol (a b c x y z : ℝ) :
    (b*z-c*y)^2 + (c*x-a*z)^2 + (a*y-b*x)^2 =
      (a^2+b^2+c^2)*(x^2+y^2+z^2) - (a*x+b*y+c*z)^2 := by
  ring

/-- The three discrete wave numbers 2 sin(kᵢ Δx/2) give a sharp squared
curl bound of twelve before restoring the grid pitch. -/
theorem symbol_bound (a b c x y z : ℝ)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) :
    (b*z-c*y)^2 + (c*x-a*z)^2 + (a*y-b*x)^2 ≤ 12*(x^2+y^2+z^2) := by
  have each (v : ℝ) (hv : |v| ≤ 2) : v^2 ≤ 4 := by
    rw [abs_le] at hv
    nlinarith [hv.1, hv.2]
  rw [curl_symbol]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [each a ha, each b hb, each c hc])
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))

/-- A forward Bloch seam multiplies a quadrature pair by exp(−iφ).
It is an isometry, so the opposite phase is its inverse and adjoint. -/
theorem bloch_norm (φ x y : ℝ) :
    (Real.cos φ*x + Real.sin φ*y)^2 + (Real.cos φ*y - Real.sin φ*x)^2 = x^2+y^2 := by
  calc
    _ = (Real.sin φ^2 + Real.cos φ^2)*(x^2+y^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

end PhyslibElectromagnetism.Yee
