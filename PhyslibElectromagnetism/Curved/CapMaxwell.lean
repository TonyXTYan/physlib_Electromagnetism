/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.CapDensity
public import PhyslibElectromagnetism.Curved.CapClosed
public import PhyslibElectromagnetism.Curved.FieldMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vacuum Maxwell equations on the whole bifurcation sphere

The cap chart is valid on either open hemisphere. This covers
the rotation axis, including the two poles of the bifurcation
sphere where both radial coordinates vanish. The latitude
chart covers the equator and both overlaps.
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

/-- Both vacuum Maxwell laws with the positive volume factor and
inverse metric of the regular disk chart. -/
theorem disk_maxwell (H : Simple M a Q h) (hx : diskValid a h x) :
    closed (field (diskGauge M a Q h)) x ∧
    ∀ j, divergence (flux (diskVolume M a h) (diskInverse M a h) (field (diskGauge M a Q h))) x j = 0 :=
  ⟨(disk_faraday H hx).1, disk_divergence H hx (cap_closed H hx)⟩

/-- At the centre of either polar chart, the radial electric
component on the bifurcation sphere has a finite closed form. -/
theorem pole (H : Simple M a Q h) :
    field (diskGauge M a Q h) 0 V₀ U₁ =
      -Q*(h^2-a^2)/((h-M)*(h^2+a^2)) := by
  have hx : diskValid a h 0 := by
    simp [diskValid, axisScale, heightSq, diskSq, radius, offset, H.radius]
  rw [cap_curl H hx]
  simp [disc, cap, skew, eCap, axisScale, heightSq, diskSq, radius, offset]
  field_simp [H.radius]

end HorizonField

end PhyslibElectromagnetism.Curved.Kruskal
