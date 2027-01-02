/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CapProfiles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lowering the dual density on both polar caps

The orientation of projection contributes a minus sign. Retaining
the height factor in the dual eliminates square roots, including
at the pole itself. Only d, Σ and the squared height enter
denominators.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

namespace HorizonField

private theorem six {A D : Tensor} (g : Tensor) {w : ℝ}
    (ha : ∀ i j, A i j = -A j i) (hd : ∀ i j, D i j = -D j i)
    (h₁ : raise g A V₀ U₁ = w * D V₀ U₁) (h₂ : raise g A V₀ Z₂ = w * D V₀ Z₂)
    (h₃ : raise g A V₀ P₃ = w * D V₀ P₃) (h₄ : raise g A U₁ Z₂ = w * D U₁ Z₂)
    (h₅ : raise g A U₁ P₃ = w * D U₁ P₃) (h₆ : raise g A Z₂ P₃ = w * D Z₂ P₃) :
    ∀ i j, raise g A i j = w * D i j := by
  have rev (i j : Idx) (h : raise g A j i = w * D j i) : raise g A i j = w * D i j := by
    rw [raise_skew g A ha i j, hd i j, h, mul_neg]
  have diag (i : Idx) : raise g A i i = w * D i i := by
    have e : D i i = 0 := by linarith only [hd i i]
    rw [e,mul_zero]
    linarith only [raise_skew g A ha i i]
  intro i j
  fin_cases i <;> fin_cases j <;> first | assumption | apply diag | apply rev; assumption

private theorem swap (b c d e f g : ℝ) (i j : Idx) :
    skew b c d e f g i j = -skew b c d e f g j i := (neg_sub _ _).symm

set_option maxHeartbeats 14000000 in
private theorem disk_algebra {d a S B L X Y U V Z : ℝ} (hd : d ≠ 0) (hs : S ≠ 0)
    (hz : Z ≠ 0) (he : B = S + a^2*(X^2+Y^2)) (hk : Z = 1-(X^2+Y^2)) (f b : ℝ) :
    let z := U*V
    let D := z*(z+2*d)
    let n := (S-z*L)/d
    let p := a*L/d
    let G := diskComponents
      (U^2 * (2*n*L - n^2 + (X^2+Y^2)*p^2)/S) n
      (U*(a*((z+2*d)*n-S) + B*p)/S) (-a*V)
      S (a^2*(2*B-D-a^2*(X^2+Y^2))/S) Z X Y
    let F := cap d a S B L U V X Y f b
    let H := complement (cap d a S B L U V X Y (Z*b) (-f))
    ∀ i j, raise G H i j = -((B-U*V*L)/d*S) * F i j := by
  intro z D n p G F H
  apply six G
  · simp only [H, cap, star]
    apply swap
  · apply swap
  all_goals
    simp only [G,F,H,cap,star,raise,sum4]
    simp [skew, diskComponents, frame, twist, meridian]
    dsimp only [D, n, p, z]
    field_simp
    rw [he, hk]
    ring

/-- On the whole disk the metric lowers the complementary density
to the physical two-form, up to the signed volume factor. -/
theorem disk_lower (H : Simple M a Q h) (hx : diskValid a h x) (i j : Idx) :
    raise (diskMetric M a h x) (complement (scaledDual M a Q h x)) i j =
      -((h^2+a^2)/(h-M)*axisScale a h x) * disc M a h x (eCap a Q h x) (bCap a Q h x) i j := by
  have he : radius h x^2+a^2 = axisScale a h x + a^2*(x Z₂^2+x P₃^2) := by
    unfold axisScale heightSq diskSq
    ring
  have hh := disk_algebra (U := x U₁) (V := x V₀) (L := radius h x+h)
    H.slope hx.2 hx.1.ne' he rfl (eCap a Q h x) (bCap a Q h x) i j
  have hz : radius h x^2+a^2-x U₁*x V₀*(radius h x+h) = h^2+a^2 := by
    unfold radius offset
    ring
  rw [hz] at hh
  exact hh

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
