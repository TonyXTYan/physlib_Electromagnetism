/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RegularAxis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hemisphere transitions for the bifurcation chart

On either punctured hemisphere use the orthogonal projection
X = √(1 − u²) cos φ, Y = √(1 − u²) sin φ. The ray where a principal
argument jumps is allowed. A principal argument is used only to
exhibit a preimage, never as a global smooth inverse.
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

/-- Overlap of (V,U,u,φ) with a hemisphere disk. -/
def offAxis (x : SpaceTime 3) : Prop := 0 < 1 - x X₂ ^ 2 ∧ x X₂ ≠ 0

/-- Projection onto either disk, preserving both Kruskal coordinates. -/
def diskMap (x : SpaceTime 3) : SpaceTime 3 :=
  let r := Real.sqrt (1 - x X₂ ^ 2)
  ⟨Sum.elim (fun _ => x V₀) ![x U₁, r * Real.cos (x Y₃), r * Real.sin (x Y₃)]⟩

/-- The squared radius on the projected disk equals sin² θ. -/
theorem disk_projection (hx : offAxis x) : diskSq (diskMap x) = 1 - x X₂ ^ 2 := by
  change (Real.sqrt (1 - x X₂ ^ 2) * Real.cos (x Y₃)) ^ 2 +
    (Real.sqrt (1 - x X₂ ^ 2) * Real.sin (x Y₃)) ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt hx.1.le]
  linear_combination (1-x X₂ ^ 2) * Real.sin_sq_add_cos_sq (x Y₃)

/-- Squared height is independent of the choice of hemisphere sign. -/
theorem height_projection (hx : offAxis x) : heightSq (diskMap x) = x X₂ ^ 2 := by
  rw [heightSq, disk_projection hx, sub_sub_cancel]

/-- The disk and angular expressions give the same Σ. -/
theorem scale_projection (a h : ℝ) (hx : offAxis x) :
    axisScale a h (diskMap x) = scale a h x := by
  rw [axisScale, height_projection hx]
  rfl

/-- The nonsingularity conditions transform on the overlap. -/
theorem valid_projection (hx : offAxis x) (hs : valid a h x) : diskValid a h (diskMap x) := by
  rw [diskValid, height_projection hx, scale_projection a h hx]
  exact ⟨sq_pos_of_ne_zero hx.2, hs.1⟩

/-- Every noncentral point on either open disk comes from the
original angular chart, with either prescribed hemisphere sign. -/
theorem disk_covered (hy : 0 < diskSq x) (hz : 0 < heightSq x)
    (s : ℝ) (hs : s^2 = 1) :
    ∃ y, offAxis y ∧ y X₂ = s * Real.sqrt (heightSq x) ∧ diskMap y = x := by
  let z : ℂ := ⟨x X₂,x Y₃⟩
  have hn : ‖z‖ = Real.sqrt (diskSq x) := by
    rw [Complex.norm_def]
    congr 1
    change x X₂*x X₂ + x Y₃*x Y₃ = _
    simp [diskSq, sq]
  have hp : 0 < ‖z‖ := hn.symm ▸ (Real.sqrt_pos.2 hy)
  let u := s * Real.sqrt (heightSq x)
  have hu : u^2 = heightSq x := by
    unfold u
    rw [mul_pow, hs, Real.sq_sqrt hz.le, one_mul]
  have e : 1-u^2 = diskSq x := by rw [hu,heightSq,sub_sub_cancel]
  let y : SpaceTime 3 := ⟨Sum.elim (fun _ => x V₀) ![x U₁,u,z.arg]⟩
  refine ⟨y, ⟨show 0 < 1-u^2 from e.symm ▸ hy, show u ≠ 0 from ?_⟩,rfl,?_⟩
  · intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hu
    exact hz.ne hu
  · have hc := Complex.cos_arg (norm_pos_iff.mp hp)
    have hw := Complex.sin_arg z
    ext i
    fin_cases i
    · rfl
    · rfl
    · change Real.sqrt (1-u^2) * Real.cos z.arg = x X₂
      rw [e, ← hn,hc,mul_div_cancel₀ _ hp.ne']
    · change Real.sqrt (1-u^2) * Real.sin z.arg = x Y₃
      rw [e, ← hn,hw,mul_div_cancel₀ _ hp.ne']

/-- Push a tangent in the (V,U,u,φ) basis forward to the disk. -/
def diskPush (x : SpaceTime 3) (v : Form) : Form :=
  let X := diskMap x X₂
  let Y := diskMap x Y₃
  let k := -x X₂ * v X₂ / (1 - x X₂ ^ 2)
  Sum.elim (fun _ => v V₀) ![v U₁,k*X-Y*v Y₃,k*Y+X*v Y₃]

/-- The proposed tangent change is the actual derivative along
every differentiable curve through the overlap. -/
theorem disk_derivative {γ : ℝ → SpaceTime 3} {v : Form} {t : ℝ}
    (hx : offAxis (γ t)) (hv : ∀ i, HasDerivAt (fun s => γ s i) (v i) t) (i : Idx) :
    HasDerivAt (fun s => diskMap (γ s) i) (diskPush (γ t) v i) t := by
  have dr := ((hasDerivAt_const t (1 : ℝ)).sub ((hv X₂).pow 2)).sqrt hx.1.ne'
  have hr := (Real.sqrt_pos.2 hx.1).ne'
  have hk : (0 - 2 * γ t X₂ * v X₂) / (2 * Real.sqrt (1 - γ t X₂ ^ 2)) =
      -γ t X₂ * v X₂ / (1 - γ t X₂ ^ 2) * Real.sqrt (1 - γ t X₂ ^ 2) := by
    field_simp [hx.1.ne']
    rw [Real.sq_sqrt hx.1.le]
    ring
  fin_cases i
  · exact hv V₀
  · exact hv U₁
  · convert dr.mul (hv Y₃).cos using 1
    · rfl
    change -γ t X₂ * v X₂ / (1 - γ t X₂ ^ 2) *
      (Real.sqrt (1 - γ t X₂ ^ 2) * Real.cos (γ t Y₃)) -
      Real.sqrt (1 - γ t X₂ ^ 2) * Real.sin (γ t Y₃) * v Y₃ = _
    norm_num at hk ⊢
    rw [hk]
    ring
  · convert dr.mul (hv Y₃).sin using 1
    · rfl
    change -γ t X₂ * v X₂ / (1 - γ t X₂ ^ 2) *
      (Real.sqrt (1 - γ t X₂ ^ 2) * Real.sin (γ t Y₃)) +
      Real.sqrt (1 - γ t X₂ ^ 2) * Real.cos (γ t Y₃) * v Y₃ = _
    norm_num at hk ⊢
    rw [hk]
    ring

/-- The area form of the infinitesimal planar rotation pulls back to
(1 − u²) dφ on both hemispheres. -/
theorem twist_push (hx : offAxis x) (v : Form) :
    diskMap x X₂ * diskPush x v Y₃ - diskMap x Y₃ * diskPush x v X₂ =
      (1-x X₂ ^ 2) * v Y₃ := by
  let k := -x X₂ * v X₂ / (1 - x X₂ ^ 2)
  change diskMap x X₂ * (k * diskMap x Y₃ + diskMap x X₂ * v Y₃) -
      diskMap x Y₃ * (k * diskMap x X₂ - diskMap x Y₃ * v Y₃) = _
  have hy := disk_projection hx
  unfold diskSq at hy
  linear_combination v Y₃ * hy

/-- The radial differential in the plane pulls back to −u du. -/
theorem meridian_push (hx : offAxis x) (v : Form) :
    diskMap x X₂ * diskPush x v X₂ + diskMap x Y₃ * diskPush x v Y₃ =
      -x X₂ * v X₂ := by
  let k := -x X₂ * v X₂ / (1 - x X₂ ^ 2)
  change diskMap x X₂ * (k * diskMap x X₂ - diskMap x Y₃ * v Y₃) +
      diskMap x Y₃ * (k * diskMap x Y₃ + diskMap x X₂ * v Y₃) = _
  calc
    _ = k * diskSq (diskMap x) := by unfold diskSq; ring
    _ = _ := by rw [disk_projection hx]; exact div_mul_cancel₀ _ hx.1.ne'

/-- Pullback of the round metric expressed using planar differentials. -/
theorem sphere_push (hx : offAxis x) (v w : Form) :
    diskPush x v X₂ * diskPush x w X₂ + diskPush x v Y₃ * diskPush x w Y₃ +
      (diskMap x X₂ * diskPush x v X₂ + diskMap x Y₃ * diskPush x v Y₃) *
      (diskMap x X₂ * diskPush x w X₂ + diskMap x Y₃ * diskPush x w Y₃) /
      heightSq (diskMap x) =
    v X₂ * w X₂ / (1 - x X₂ ^ 2) + (1 - x X₂ ^ 2) * v Y₃ * w Y₃ := by
  have e (X Y p q r s : ℝ) :
      (p*r+q*s)*(X^2+Y^2) = (X*p+Y*q)*(X*r+Y*s)+(X*q-Y*p)*(X*s-Y*r) := by ring
  have h := e (diskMap x X₂) (diskMap x Y₃) (diskPush x v X₂) (diskPush x v Y₃)
    (diskPush x w X₂) (diskPush x w Y₃)
  have hy := disk_projection hx
  unfold diskSq at hy
  rw [hy,meridian_push hx,meridian_push hx,twist_push hx,twist_push hx] at h
  rw [meridian_push hx,meridian_push hx,height_projection hx, (eq_div_iff hx.1.ne').mpr h]
  field_simp [hx.2,hx.1.ne']
  ring

end PhyslibElectromagnetism.Curved.Kruskal
