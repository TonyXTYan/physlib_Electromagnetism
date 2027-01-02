/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Bifurcation
public import PhyslibElectromagnetism.Curved.Dual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maxwell and dual profiles in a simple horizon chart

Use orientation (V,U,u,φ). The signed Jacobian is (h²+a²)/(h−M).
For either choice of horizon the dual field has the same two-profile
form with (electric, magnetic) replaced by (magnetic, −electric).
We verify this directly by lowering both indices of the complementary
density. This avoids all coordinate denominators in U and V.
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
open Slice

/-- The six independent slots of a skew tensor in coordinate order. -/
def skew (b c d e f g : ℝ) (i j : Idx) : ℝ :=
  let A := fun i j : Idx =>
    if i = V₀ then if j = U₁ then b else if j = Z₂ then c else if j = P₃ then d else 0
    else if i = U₁ then if j = Z₂ then e else if j = P₃ then f else 0
    else if i = Z₂ ∧ j = P₃ then g else 0
  A i j - A j i

/-- Complementary coefficients in the chosen orientation. -/
theorem star (b c d e f g : ℝ) :
    complement (skew b c d e f g) = skew g (-f) e d (-c) b := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [complement,skew,Slice.space,Slice.time]

/-- Bivector coefficients for a general pair of principal profiles. -/
def shape (d a S B L Y U V f b : ℝ) :=
  skew (-((S-U*V*L)/d)*f) (a*L/d*U*b) (-a*Y*U*f) 0 (-a*Y*V*f) (-B*b)

/-- Written with the physical radius and latitude. -/
def form (M a h : ℝ) (x : SpaceTime 3) (f b : ℝ) :=
  let r := radius h x
  shape (h-M) a (scale a h x) (r^2+a^2) (r+h) (1-x Z₂^2) (x U₁) (x V₀) f b

set_option maxHeartbeats 5500000 in
private theorem algebra {d a S B L Y U V : ℝ} (hd : d ≠ 0) (hs : S ≠ 0) (hy : Y ≠ 0)
    (he : B = S + a^2*Y) (f b : ℝ) :
    let G := coefficients d a S B L Y U V
    let F := shape d a S B L Y U V f b
    let H := complement (shape d a S B L Y U V b (-f))
    ∀ i j, raise G H i j = (B-U*V*L)/d*S * F i j := by
  intro G F H i j
  subst B
  simp only [G, F, H, shape, star, raise, sum4]
  simp [skew]
  fin_cases i <;> fin_cases j <;> simp [coefficients,frame] <;> field_simp <;> ring

/-- The physical field is recovered by lowering the signed dual
density. This identity includes V = U = 0. -/
theorem lower (H : Simple M a Q h) (hx : valid a h x) (f b : ℝ) (i j : Idx) :
    raise (bridge M a h x) (complement (form M a h x b (-f))) i j =
      (h^2+a^2)/(h-M)*scale a h x * form M a h x f b i j := by
  have he : radius h x^2+a^2 = scale a h x + a^2*(1-x Z₂^2) := by unfold scale sigma; ring
  have hr := algebra (U := x U₁) (V := x V₀) (L := radius h x+h) H.slope hx.1 hx.2 he f b i j
  have hz : radius h x^2+a^2-x U₁*x V₀*(radius h x+h) = h^2+a^2 := by
    unfold radius offset
    ring
  rw [hz] at hr
  exact hr

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
