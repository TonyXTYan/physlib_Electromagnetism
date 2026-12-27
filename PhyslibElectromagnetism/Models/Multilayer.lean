/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Lossless characteristic matrices

Use exp(+iωt) with the normal along +z. A planar layer transfers the
tangential state (E, −i H) from right to left. H denotes the signed
impedance-scaled companion, −Z₀ Hₓ for TE and Z₀ Hᵧ for TM. Both channels
are in V/m. With peak phasors, the mean normal flux is Re(E H*)/(2 Z₀).
The results apply to real transfer coefficients and phase-matched interfaces
with continuous tangential fields and no sheet sources.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Multilayer

open Real

/-- Real entries mapping the two-component state across a layer. -/
structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Ordered product with the first layer on the left. -/
noncomputable def Block.join (m n : Block) : Block :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d, m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

/-- Determinant of the transfer block. -/
noncomputable def Block.det (m : Block) : ℝ := m.a*m.d - m.b*m.c

/-- Homogeneous layer with real phase δ in radians and dimensionless
wave admittance Y. The propagating model requires Y ≠ 0. -/
noncomputable def propagating (δ Y : ℝ) : Block :=
  ⟨cos δ, -sin δ / Y, Y * sin δ, cos δ⟩

/-- A real phase and nonzero real wave admittance give unit determinant. -/
theorem propagating_det (δ Y : ℝ) (h : Y ≠ 0) : (propagating δ Y).det = 1 := by
  simp only [Block.det, propagating]
  calc
    _ = sin δ ^ 2 + cos δ ^ 2 := by field_simp; ring
    _ = 1 := sin_sq_add_cos_sq δ

/-- Combining layers multiplies their determinants. -/
theorem join_det (m n : Block) : (m.join n).det = m.det * n.det := by
  unfold Block.det Block.join
  ring

/-- For a unit-determinant real stack, transferring the electric quadratures
x,y and signed magnetic quadratures u,v preserves Re(E H*) for any incident
and reflected superposition. -/
theorem flux (m : Block) (hm : m.det = 1) (x y u v : ℝ) :
    (m.a*x + m.b*v)*(m.d*u - m.c*y) + (m.a*y - m.b*u)*(m.c*x + m.d*v) =
      x*u + y*v := by
  calc
    _ = m.det * (x*u + y*v) := by unfold Block.det; ring
    _ = _ := by rw [hm, one_mul]

end PhyslibElectromagnetism.Multilayer
