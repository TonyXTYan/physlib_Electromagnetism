/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.AxisTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pullback of the disk metric and gauge

Use the coordinate derivative proved in AxisTransition. The identities
hold on both hemispheres for arbitrary tangent components. They are
valid right through U = V = 0 because the transition affects only the
angular coordinates.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating Charged
open Ingoing (frame sum4)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "X₂" => (Sum.inr 1 : Idx)
local notation "Y₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

private theorem disk_pair (vv vu vb ub S C Z X Y : ℝ) (v w : Form) :
    pair (diskComponents vv vu vb ub S C Z X Y) v w =
      vv*v V₀*w V₀ + vu*(v U₁*w V₀ + v V₀*w U₁) +
      (vb*v V₀ + ub*v U₁) * (X*w Y₃ - Y*w X₂) +
      (vb*w V₀ + ub*w U₁) * (X*v Y₃ - Y*v X₂) +
      S*(v X₂*w X₂ + v Y₃*w Y₃ + (X*v X₂ + Y*v Y₃)*(X*w X₂ + Y*w Y₃)/Z) +
      C*(X*v Y₃ - Y*v X₂)*(X*w Y₃ - Y*w X₂) := by
  simp only [pair, sum4]
  simp [diskComponents, frame, twist, meridian]
  ring

private theorem angular_pull (hx : offAxis x) (vv vu vb ub S C : ℝ) (v w : Form) :
    pair (diskComponents vv vu vb ub S C (heightSq (diskMap x))
      (diskMap x X₂) (diskMap x Y₃)) (diskPush x v) (diskPush x w) =
    pair (frame vv vu ((1-x X₂ ^ 2)*vb) 0 ((1-x X₂ ^ 2)*ub)
      (S/(1-x X₂ ^ 2)) (S*(1-x X₂ ^ 2) + C*(1-x X₂ ^ 2)^2)) v w := by
  have dv (p : Form) : diskPush x p V₀ = p V₀ := rfl
  have du (p : Form) : diskPush x p U₁ = p U₁ := rfl
  rw [disk_pair, sphere_push hx, twist_push hx, twist_push hx]
  simp only [pair, sum4]
  simp [frame, dv, du]
  ring

private theorem axial_term {S B : ℝ} (hs : S ≠ 0) (a D R : ℝ) (he : B = S+a^2*R) :
    S*R + a^2*(2*B-D-a^2*R)/S*R^2 = R*(B^2-a^2*D*R)/S := by
  rw [he]
  field_simp
  ring

private theorem unchanged (h : ℝ) (x : SpaceTime 3) : radius h (diskMap x) = radius h x := rfl

/-- Equality of the metric on any two tangent vectors throughout the
overlap of the angular and disk coordinates, for Σ ≠ 0. -/
theorem disk_pull_metric (M : ℝ) (hx : offAxis x) (hs : valid a h x) (v w : Form) :
    pair (diskMetric M a h (diskMap x)) (diskPush x v) (diskPush x w) =
      pair (bridge M a h x) v w := by
  have e : radius h x ^ 2 + a^2 = scale a h x + a^2*(1-x X₂ ^ 2) := by
    unfold scale sigma
    ring
  have dv : diskMap x V₀ = x V₀ := rfl
  have du : diskMap x U₁ = x U₁ := rfl
  have doff : offset (diskMap x) = offset x := rfl
  simp only [diskMetric, disk_projection hx, scale_projection a h hx, unchanged, dv, du, doff]
  rw [angular_pull hx, axial_term hs.1 _ _ _ e]
  simp only [bridge, coefficients, offset]
  congr 2 <;> ring

private theorem disk_contract (cv cb X Y : ℝ) (v : Form) :
    contract v (fun i => (if i = V₀ then cv else 0) + cb * twist X Y i) =
      v V₀ * cv + cb * (X*v Y₃ - Y*v X₂) := by
  simp only [contract, sum4]
  simp [twist]
  ring

/-- The potentials themselves agree on the overlap. No singular
change of electromagnetic gauge is used at either axis. -/
theorem disk_pull_gauge (M a Q h : ℝ) (hx : offAxis x) (v : Form) :
    contract (diskPush x v) (diskGauge M a Q h (diskMap x)) =
      contract v (gaugeField M a Q h x) := by
  have du : diskMap x U₁ = x U₁ := rfl
  have dv : diskPush x v V₀ = v V₀ := rfl
  unfold diskGauge
  rw [disk_contract, twist_push hx, unchanged, scale_projection a h hx, height_projection hx, du, dv]
  simp only [contract, sum4]
  simp [gaugeField]
  ring

/-- The minimally coupled particle Lagrangian from Charged is
unchanged by the transition on either punctured disk. -/
theorem disk_lagrangian (M Q q : ℝ) (hx : offAxis x) (hs : valid a h x) (v : Form) :
    Charged.lagrangian q (diskMetric M a h) (diskGauge M a Q h)
      (diskMap x) (diskPush x v) =
    Charged.lagrangian q (bridge M a h) (gaugeField M a Q h) x v := by
  rw [Charged.lagrangian, Charged.lagrangian, disk_pull_metric M hx hs, disk_pull_gauge _ _ _ _ hx]

end PhyslibElectromagnetism.Curved.Kruskal
