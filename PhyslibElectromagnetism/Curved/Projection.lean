/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SphericalTower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing from the azimuth cover to the angular sphere

Send each lifted longitude to a direction on the unit sphere. The
coordinate map respects the signed horizon gluing including the
level shift, so the projection descends to the entire glued space.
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

open Set Topology
variable {I : Set ℝ} {k u : ℝ}

namespace Spherical

/-- The signed polar coordinate and an azimuth determine a point on S². -/
def direction (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) : Sky :=
  ⟨!₂[Real.sqrt (1-u^2)*Real.cos φ, Real.sqrt (1-u^2)*Real.sin φ, u], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    convert Real.sqrt_one using 2
    simp [Fin.sum_univ_succ, mul_pow, Real.sq_sqrt (show 0 ≤ 1-u^2 by
      nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1)])]
    linear_combination (1-u^2) * Real.sin_sq_add_cos_sq φ⟩

/-- The physical direction is periodic with period 2π. -/
theorem periodic (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    direction hu (φ+2*Real.pi) = direction hu φ := by
  simp [direction]

/-- Changing the reference meridian acts by the rotation on S². -/
theorem add_angle (hu : u ∈ Ioo (-1 : ℝ) 1) (φ t : ℝ) :
    direction hu (φ+t) = spin t (direction hu φ) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [direction, spin, Real.sin_add, Real.cos_add] <;> ring

/-- Periodic projection of one regular chart. -/
def wrap (z : Region a h I) : Shell a h I :=
  ⟨(z.val.1, (z.val.2 V₀,z.val.2 U₁), direction z.property.2.2 (z.val.2 P₃)),
    z.property.1, z.property.2.1.1⟩

/-- Periodic projection is continuous on each family. -/
theorem wrap_cont (a h : ℝ) (I : Set ℝ) :
    Continuous (wrap (a := a) (h := h) (I := I)) := by
  have hc (i : Idx) : Continuous (fun z : Region a h I => z.val.2 i) :=
    (Lorentz.Vector.coordCLM i).continuous.comp (continuous_snd.comp continuous_subtype_val)
  unfold wrap
  apply Continuous.subtype_mk
  refine (continuous_fst.comp continuous_subtype_val).prodMk
    (((hc _).prodMk (hc _)).prodMk ?_)
  unfold direction
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem offset_angle (M a h k : ℝ) (z : Region a h I) :
    changeRoot M a h k z.val.2 P₃ = z.val.2 P₃ +
      changeRoot M a h k (base (wrap z)) P₃ := by
  simp [changeRoot, embed, advanced, base, wrap, read, principal]
  ring

/-- Compatibility with changing roots before or after projection. -/
theorem intertwine {J : Set ℝ} (e : Join M a Q h k I J) {z : Region a h I}
    (hz : z ∈ e.strip) : e.shift (wrap z) = wrap (e.forward z) := by
  have hq : wrap z ∈ e.belt := hz
  have hp : (e.forward z).val.2 P₃ = z.val.2 P₃ +
      changeRoot M a h k (base (wrap z)) P₃ := by
    rw [e.forward_val z hz]
    exact offset_angle _ _ _ _ _
  have ht : (e.forward z).val.2 Z₂ = z.val.2 Z₂ := by
    rw [e.forward_val z hz]
    exact polar_change _ _ _ _ _
  apply Subtype.ext
  rw [e.shift_eq hq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change z.val.1 + (if side z.val.2 then 0 else e.step) = (e.forward z).val.1
    rw [e.forward_val z hz]
  · change _ = ((e.forward z).val.2 V₀,(e.forward z).val.2 U₁)
    rw [e.forward_val z hz]
    rfl
  · change spin (changeRoot M a h k (base (wrap z)) P₃) (direction z.property.2.2 (z.val.2 P₃)) =
      direction (e.forward z).property.2.2 ((e.forward z).val.2 P₃)
    rw [← add_angle, hp]
    apply Subtype.ext
    simp only [direction,ht]

end Spherical

namespace Pair

open Spherical
variable (p : Pair M a Q h k)

/-- The unwrapped longitude projects onto physical directions in
either spherical chart, with the same result in the common region. -/
def project : p.Extension → p.Spacetime :=
  Quotient.lift (Sum.elim (Weld.left p.join.physical ∘ wrap)
    (Weld.right p.join.physical ∘ wrap)) (by
      rintro (y | y) (z | z) he
      · change y = z at he
        rw [he]
      · change y ∈ p.join.strip ∧ p.join.forward y = z at he
        rw [← he.2]
        exact (Weld.overlap _ _ _).mpr ⟨he.1, intertwine p.join he.1⟩
      · change z ∈ p.join.strip ∧ p.join.forward z = y at he
        rw [← he.2]
        exact ((Weld.overlap p.join.physical (wrap z) (wrap (p.join.forward z))).mpr ⟨he.1, intertwine p.join he.1⟩).symm
      · change y = z at he
        rw [he])

/-- Projection respects the topology of both quotients. -/
theorem project_cont : Continuous p.project := by
  apply Continuous.quotient_lift
  exact continuous_sum_dom.mpr
    ⟨(Weld.left_open p.join.physical).continuous.comp (wrap_cont _ _ _),
     (Weld.right_open p.join.physical).continuous.comp (wrap_cont _ _ _)⟩

end Pair

end PhyslibElectromagnetism.Curved.Kruskal
