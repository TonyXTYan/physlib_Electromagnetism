/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonHodge
public import PhyslibElectromagnetism.Curved.AxisDeterminant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polar components of the two Maxwell profiles

In (V,U,X,Y) the height squared is Z = 1−X²−Y². Write the
magnetic profile as height times b. Reversing both the height
and the projection orientation leaves the physical flux unchanged.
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

/-- Six regular components on a cap in the order VU,VX,VY,UX,UY,XY. -/
def cap (d a S B L U V X Y f b : ℝ) :=
  skew (-((S-U*V*L)/d)*f)
    (-(a*L/d)*U*b*X + a*U*f*Y) (-(a*L/d)*U*b*Y - a*U*f*X)
    (a*V*f*Y) (-a*V*f*X) (B*b)

/-- Components evaluated on the disk. -/
def disc (M a h : ℝ) (x : SpaceTime 3) (f b : ℝ) :=
  let r := radius h x
  cap (h-M) a (axisScale a h x) (r^2+a^2) (r+h) (x U₁) (x V₀) (x Z₂) (x P₃) f b

/-- The electric profile. -/
def eCap (a Q h : ℝ) (x : SpaceTime 3) :=
  Q*(radius h x^2-a^2*heightSq x)/axisScale a h x^2

/-- The magnetic profile with the height factor removed. -/
def bCap (a Q h : ℝ) (x : SpaceTime 3) :=
  2*a*Q*radius h x/axisScale a h x^2

/-- Dual field in the positive-height projection, scaled by √Z. -/
def scaledDual (M a Q h : ℝ) (x : SpaceTime 3) :=
  disc M a h x (heightSq x * bCap a Q h x) (-eCap a Q h x)

/-- Local dual field on the disk. -/
def capDual (M a Q h : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  scaledDual M a Q h x i j / Real.sqrt (heightSq x)

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
