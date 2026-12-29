/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Rotating
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# First derivatives in the cosine chart

These scalar expressions are shared by the Boyer–Lindquist and ingoing
Kerr–Newman calculations. The parameters of a jet specify the domain on
which its differentiation rules are valid. In the ingoing chart the
expressions use only reciprocals of Σ and 1−u², so the reference domain
can be chosen with a strictly positive horizon polynomial.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Rotating

open SpaceTime GeneralRelativity
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}

/-- A scalar field with its certified first partial derivatives on the
regular chart, in the order t,r,u,φ. -/
structure Jet (M a Q : ℝ) where
  val : SpaceTime 3 → ℝ
  slope : Idx → SpaceTime 3 → ℝ
  diff : ∀ {x}, regular M a Q x → DifferentiableAt ℝ val x
  correct : ∀ {x}, regular M a Q x → ∀ i, ∂_ i val x = slope i x

namespace Jet

/-- Constant scalar on the chart. -/
def C (c : ℝ) : Jet M a Q :=
  ⟨fun _ => c, fun _ _ => 0, fun _ => differentiableAt_const _, fun _ i => deriv_const_at i c _⟩

/-- The coordinate function with its Kronecker derivative. -/
def coord (j : Idx) : Jet M a Q :=
  ⟨fun z => z j, fun i _ => if i = j then 1 else 0,
    fun _ => differentiableAt_coord j _, fun _ i => deriv_apply_self j i _⟩

/-- The zero field and its four vanishing derivatives. -/
instance : Zero (Jet M a Q) := ⟨C 0⟩

/-- Pointwise addition with the chart derivative of a sum. -/
instance : Add (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z + g.val z, fun i z => f.slope i z + g.slope i z,
    fun hx => (f.diff hx).add (g.diff hx), fun hx i => by
      rw [deriv_add_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Pointwise subtraction with the chart derivative of a difference. -/
instance : Sub (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z - g.val z, fun i z => f.slope i z - g.slope i z,
    fun hx => (f.diff hx).sub (g.diff hx), fun hx i => by
      rw [deriv_sub_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Pointwise multiplication with the chart product rule. -/
instance : Mul (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z * g.val z, fun i z => f.slope i z * g.val z + f.val z * g.slope i z,
    fun hx => (f.diff hx).mul (g.diff hx), fun hx i => by
      rw [deriv_mul_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Negation of both the field and its first derivatives. -/
instance : Neg (Jet M a Q) := ⟨fun f =>
  ⟨fun z => -f.val z, fun i z => -f.slope i z,
    fun hx => (f.diff hx).neg, fun hx i => by rw [deriv_neg_at, f.correct hx]⟩⟩

/-- Reciprocal only needs a nonvanishing denominator on the regular set. -/
def recip (f : Jet M a Q) (h : ∀ {z}, regular M a Q z → f.val z ≠ 0) : Jet M a Q :=
  ⟨fun z => (f.val z)⁻¹, fun i z => -f.slope i z * (f.val z)⁻¹ * (f.val z)⁻¹,
    fun hx => (f.diff hx).inv (h hx), fun hx i => by
      rw [deriv_inv_at i (f.diff hx) (h hx), f.correct hx]⟩

variable (f g : Jet M a Q) (i : Idx) (z : SpaceTime 3)
/-- Value of the zero field. -/
@[simp] theorem val_zero : (0 : Jet M a Q).val z = 0 := rfl
/-- Partial derivative of the zero field. -/
@[simp] theorem slope_zero : (0 : Jet M a Q).slope i z = 0 := rfl
/-- Value of a sum. -/
@[simp] theorem val_add : (f+g).val z = f.val z + g.val z := rfl
/-- Partial derivative of a sum. -/
@[simp] theorem slope_add : (f+g).slope i z = f.slope i z + g.slope i z := rfl
/-- Value of a difference. -/
@[simp] theorem val_sub : (f-g).val z = f.val z - g.val z := rfl
/-- Partial derivative of a difference. -/
@[simp] theorem slope_sub : (f-g).slope i z = f.slope i z - g.slope i z := rfl
/-- Value of a product. -/
@[simp] theorem val_mul : (f*g).val z = f.val z * g.val z := rfl
/-- Partial derivative of a product. -/
@[simp] theorem slope_mul : (f*g).slope i z = f.slope i z * g.val z + f.val z * g.slope i z := rfl
/-- Value of a negated field. -/
@[simp] theorem val_neg : (-f).val z = -f.val z := rfl
/-- Partial derivative of a negated field. -/
@[simp] theorem slope_neg : (-f).slope i z = -f.slope i z := rfl

/-- Square of the radius plus the squared rotation parameter. -/
def B : Jet M a Q := coord R₁ * coord R₁ + C (a^2)

/-- Squared sine in the cosine chart. -/
def Y : Jet M a Q := C 1 - coord U₂ * coord U₂

/-- The volume factor Σ. -/
def S : Jet M a Q := coord R₁ * coord R₁ + C (a^2) * (coord U₂ * coord U₂)

/-- The horizon polynomial Δ. -/
def D : Jet M a Q := B - C (2*M) * coord R₁ + C (Q^2)

/-- Inverse of Σ. -/
def s : Jet M a Q := recip S fun hx => by simpa [S, C, coord, ← pow_two, weight, sigma] using hx.1
/-- Inverse of Δ. -/
def d : Jet M a Q := recip D fun hx => by simpa [D, B, C, coord, ← pow_two, delta] using hx.2.1
/-- Inverse of 1−u². -/
def y : Jet M a Q := recip Y fun hx => by simpa [Y, C, coord, ← pow_two] using hx.2.2

/-- Value of Σ in the cosine chart. -/
@[simp] theorem val_S : (S : Jet M a Q).val z = weight a z := by
  simp [S, C, coord, weight, sigma, pow_two]
/-- Value of Δ in the cosine chart. -/
@[simp] theorem val_D : (D : Jet M a Q).val z = delta M a Q (z R₁) := by
  simp [D, B, C, coord, delta, pow_two]
/-- Value of 1−u² in the cosine chart. -/
@[simp] theorem val_Y : (Y : Jet M a Q).val z = 1 - z U₂ ^ 2 := by
  simp [Y, C, coord, pow_two]
/-- Value of r² + a² in the cosine chart. -/
@[simp] theorem val_B : (B : Jet M a Q).val z = z R₁ ^ 2 + a^2 := by
  simp [B, C, coord, pow_two]

/-- Partial derivative of the reciprocal of Σ in the cosine chart. -/
@[simp] theorem slope_s : (s : Jet M a Q).slope i z =
    -(S : Jet M a Q).slope i z * (weight a z)⁻¹ * (weight a z)⁻¹ := by simp [s, recip]
/-- Partial derivative of the reciprocal of Δ in the cosine chart. -/
@[simp] theorem slope_d : (d : Jet M a Q).slope i z =
    -(D : Jet M a Q).slope i z * (delta M a Q (z R₁))⁻¹ * (delta M a Q (z R₁))⁻¹ := by simp [d, recip]
/-- Partial derivative of the reciprocal of 1−u² in the cosine chart. -/
@[simp] theorem slope_y : (y : Jet M a Q).slope i z =
    -(Y : Jet M a Q).slope i z * (1 - z U₂ ^ 2)⁻¹ * (1 - z U₂ ^ 2)⁻¹ := by simp [y, recip]

/-- Value of the reciprocal of Σ in the cosine chart. -/
@[simp] theorem val_s : (s : Jet M a Q).val z = (weight a z)⁻¹ := by simp [s, recip]
/-- Value of the reciprocal of Δ in the cosine chart. -/
@[simp] theorem val_d : (d : Jet M a Q).val z = (delta M a Q (z R₁))⁻¹ := by simp [d, recip]
/-- Value of the reciprocal of 1−u² in the cosine chart. -/
@[simp] theorem val_y : (y : Jet M a Q).val z = (1 - z U₂ ^ 2)⁻¹ := by simp [y, recip]

/-- Partial derivative of r² + a² in the cosine chart. -/
@[simp] theorem slope_B : (B : Jet M a Q).slope i z =
    (if i = R₁ then 2 * z R₁ else 0) := by
  by_cases h : i = R₁ <;> simp [B, C, coord, h, two_mul]
/-- Partial derivative of Δ in the cosine chart. -/
@[simp] theorem slope_D : (D : Jet M a Q).slope i z =
    (if i = R₁ then 2 * (z R₁ - M) else 0) := by
  by_cases h : i = R₁ <;> simp [D, C, coord, h, mul_sub]
/-- Partial derivative of 1−u² in the cosine chart. -/
@[simp] theorem slope_Y : (Y : Jet M a Q).slope i z =
    (if i = U₂ then -(2 * z U₂) else 0) := by
  by_cases h : i = U₂ <;> simp [Y, C, coord, h, two_mul]
/-- Partial derivative of Σ in the cosine chart. -/
@[simp] theorem slope_S : (S : Jet M a Q).slope i z =
    (if i = R₁ then 2 * z R₁ else if i = U₂ then 2 * a^2 * z U₂ else 0) := by
  fin_cases i <;> simp [S, C, coord] <;> ring

end Jet

end PhyslibElectromagnetism.Curved.Rotating
