/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonMaxwell
public import PhyslibElectromagnetism.Curved.CapPotential
public import PhyslibElectromagnetism.Curved.Crossing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faraday tensor on the overlaps of a bifurcation chart

Use the actual Jacobians of the advanced and disk transitions. This
compares the differentiated fields independently of the choice of
gauge, on both signed halves and both hemispheres.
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

set_option maxHeartbeats 1500000 in
private theorem through {d a S B L Y U V : ℝ} (hd : d ≠ 0) (hv : V ≠ 0)
    (he : B = S+a^2*Y) (f b : ℝ) :
    pull (differential d a (B-U*V*L) U V) (Rotating.mixed f (a*b) (-a*Y*f) (-B*b)) =
    shape d a S B L Y U V f b := by
  subst B
  funext i j
  simp only [pull,sum4]
  fin_cases i <;> fin_cases j <;> simp [differential,Rotating.mixed,Rotating.entries,shape,skew] <;>
    field_simp <;> ring

/-- The curl of the smooth potential in signed coordinates is the
pullback of the ingoing Faraday field everywhere on the overlap. -/
theorem advanced_field (H : Simple M a Q h) (hx : valid a h x) (hv : x V₀ ≠ 0) :
    pull (fun i j => ∂_ j (fun z => advanced M a h z i) x)
      (field (potential a Q) (advanced M a h x)) = field (gaugeField M a Q h) x := by
  have he : radius h x^2+a^2 = scale a h x + a^2*(1-x Z₂^2) := by unfold scale sigma; ring
  have ht := through (U := x U₁) (L := radius h x+h) H.slope hv he
  have e : radius h x^2+a^2-x U₁*x V₀*(radius h x+h) = h^2+a^2 := by
    unfold radius offset
    ring
  have hr : advanced M a h x U₁ = radius h x := by simp [advanced]
  have hu : advanced M a h x Z₂ = x Z₂ := by simp [advanced]
  have hw : weight a (advanced M a h x) ≠ 0 := by rw [weight,hr,hu]; exact hx.1
  rw [e] at ht
  rw [electric_curl H hx, field_eq Q hw]
  simp only [jacobian M a h hv, hr, hu]
  exact ht _ _

set_option maxHeartbeats 2400000 in
private theorem project (hx : offAxis x) (d a S B L U V f b : ℝ) :
    pull (fun i j => diskJacobian x i j)
      (cap d a S B L U V (diskMap x Z₂) (diskMap x P₃) f b) =
    shape d a S B L (1-x Z₂^2) U V f (b*x Z₂) := by
  have hr := disk_projection hx
  unfold diskSq at hr
  have hn : (diskMap x Z₂)^2 + (diskMap x P₃)^2 ≠ 0 := hr.symm ▸ hx.1.ne'
  funext i j
  simp only [pull,sum4,diskJacobian,Matrix.of_apply,diskPush]
  fin_cases i <;> fin_cases j <;> simp [axisBasis,cap,shape,skew]
  all_goals
    first | (rw [← hr]; field_simp; ring) | ring

/-- The polar and latitude fields agree on every common point. -/
theorem disk_field (H : Simple M a Q h) (hx : valid a h x) (ho : offAxis x) :
    pull (fun i j => diskJacobian x i j) (field (diskGauge M a Q h) (diskMap x)) =
      field (gaugeField M a Q h) x := by
  rw [cap_curl H (valid_projection ho hx), electric_curl H hx]
  have hr : radius h (diskMap x) = radius h x := rfl
  have hu : diskMap x U₁ = x U₁ := rfl
  have hv : diskMap x V₀ = x V₀ := rfl
  simp only [disc, eCap, bCap, scale_projection a h ho, height_projection ho, hr, hu, hv]
  rw [project ho, div_mul_eq_mul_div]
  rfl

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
