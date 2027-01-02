/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.BianchiCurvature
public import PhyslibElectromagnetism.Curved.BianchiMatter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Maxwell evolution and compact stationarity on the Bianchi I chart

The homogeneous equation dF = 0 gives flux freezing for a field aligned
with the symmetry axis. For constant coordinate flux m the two-form
is obtained from A = m x dy, which also solves the source-free Maxwell
equation. Matter is neutral and comoving, the electric field is zero,
and the anisotropic Maxwell stress gravitates.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

open SpaceTime GeneralRelativity
open scoped SpaceTime

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Y₂" => (Sum.inr 1 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

variable {f : ℝ → State} {x v : State} {z : SpaceTime 3} {t γ : ℝ}

variable {a b : ℝ}

/-- The homogeneous Maxwell equation is equivalent to the axial
induction equation, using only the scale-factor kinematics. -/
theorem induction_iff (hp : Physical (f (z T₀))) (hk : Kinematic f (z T₀))
    (dv : HasDerivAt f v (z T₀)) :
    closed (fun y => magnetic (f (y T₀))) z ↔ v 6 = -2*f (z T₀) 2*f (z T₀) 6 := by
  let m := fun s => f s 0 ^ 2 * f s 6
  let c := f (z T₀) 0 ^ 2 * (2*f (z T₀) 2*f (z T₀) 6 + v 6)
  have dm : HasDerivAt m c (z T₀) := by
    convert (hk.1.pow 2).fun_mul (hasDerivAt_pi.mp dv 6) using 1
    norm_num [c]
    ring
  have de (i j k : Idx) :
      ∂_ i (fun y : SpaceTime 3 => magnetic (f (y T₀)) j k) z =
      c * axial j k * (if i = T₀ then 1 else 0) :=
    deriv_comp_coord _ _ T₀ z (dm.mul_const (axial j k)) i
  simp only [closed, de]
  constructor
  · intro h
    have hc : c = 0 := by simpa [axial] using h T₀ X₁ Y₂
    have he := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero 2 hp.1.ne')
    linarith
  · intro h
    have e : c = 0 := by unfold c; rw [h]; ring
    simp [e]

/-- A linear potential for any prescribed constant magnetic flux. -/
def potential (m : ℝ) (z : SpaceTime 3) (i : Idx) :=
  if i = Y₂ then m * z X₁ else 0

/-- The linear potential is C² on spacetime. -/
theorem smooth_potential (m : ℝ) (z : SpaceTime 3) (i : Idx) :
    ContDiffAt ℝ 2 (fun y => potential m y i) z := by
  by_cases h : i = Y₂
  · simp only [potential, h, ite_true]
    exact contDiffAt_const.mul (contDiffAt_coord X₁ 2 z)
  · simp only [potential, ite_eq_right h]
    exact contDiffAt_const

/-- Exterior differentiation gives the axial two-form. -/
theorem field_eq (m : ℝ) (z : SpaceTime 3) (i j : Idx) :
    field (potential m) z i j = m * axial i j := by
  have h (i j : Idx) : ∂_ i (fun y => potential m y j) z =
      if j = Y₂ then m * (if i = X₁ then 1 else 0) else 0 := by
    by_cases e : j = Y₂
    · simp only [potential, e, ite_true]
      rw [deriv_const_mul_at i m (differentiableAt_coord X₁ z), deriv_apply_self]
    · simp [potential, e, deriv_const_at]
  simp only [field, curl, h]
  fin_cases i <;> fin_cases j <;> simp [axial]

/-- Contravariant field density for constant coordinate flux m. -/
theorem density (hp : Physical (f (z T₀))) (m : ℝ) (i j : Idx) :
    flux (Gravity.weight (chart f)) (chart f).ginvComp (field (potential m)) z i j =
      m * f (z T₀) 1 / f (z T₀) 0 ^ 2 * axial i j := by
  have hA := hp.1.ne'
  simp only [flux, weight hp, raise, four, chart_gi, field_eq]
  fin_cases i <;> fin_cases j <;> simp [axial, volume, inverse, diagonal] <;> field_simp

private theorem density_near (hp : Physical (f (z T₀))) (hc : ContinuousAt f (z T₀))
    (m : ℝ) (i j : Idx) :
    (fun y => flux (Gravity.weight (chart f)) (chart f).ginvComp (field (potential m)) y i j)
      =ᶠ[𝓝 z] (fun y : SpaceTime 3 => m * f (y T₀) 1 / f (y T₀) 0 ^ 2 * axial i j) := by
  have hs := hc.preimage_mem_nhds (physical_open.mem_nhds hp)
  filter_upwards [(differentiableAt_coord T₀ z).continuousAt.preimage_mem_nhds hs] with y hy
  exact density (z := y) hy m i j

/-- All source-free divergence equations hold at every regular event,
even when the two expansion rates differ. -/
theorem source_free (hp : Physical (f (z T₀))) (hf : DifferentiableAt ℝ f (z T₀))
    (m : ℝ) (j : Idx) :
    divergence (flux (Gravity.weight (chart f)) (chart f).ginvComp (field (potential m))) z j = 0 := by
  let q (s : ℝ) := m * f s 1 / f s 0 ^ 2
  have hd : DifferentiableAt ℝ q (z T₀) :=
    ((differentiableAt_const _).mul (differentiableAt_pi.mp hf 1)).div
      ((differentiableAt_pi.mp hf 0).pow 2) (pow_ne_zero 2 hp.1.ne')
  apply Finset.sum_eq_zero
  intro i _
  rw [deriv_congr_nhds i (density_near hp hf.continuousAt m i j)]
  have e := deriv_comp_coord _ _ T₀ z (hd.hasDerivAt.mul_const (axial i j)) i
  apply e.trans
  by_cases h : i = T₀ <;> simp [h, axial]

/-- Open region swept out by a proper-time interval. -/
def patch (a b : ℝ) := {z : SpaceTime 3 | z T₀ ∈ Ioo a b}

/-- Every physical C² path gives regularity for the Maxwell action on
the entire open spacetime patch. -/
theorem action_regular (hp : ∀ t ∈ Ioo a b, Physical (f t))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (m : ℝ) :
    RegularAction (patch a b) (Gravity.weight (chart f)) (chart f).ginvComp
      (field (potential m)) (fun _ _ => 0) := by
  have h (z : SpaceTime 3) (hz : z ∈ patch a b) : ContDiffAt ℝ 2 f (z T₀) :=
    hf.contDiffAt (isOpen_Ioo.mem_nhds hz)
  have hr (z : SpaceTime 3) (hz : z ∈ patch a b) : Gravity.Regular (chart f) z :=
    regular (hp _ hz) (h z hz)
  refine ⟨isOpen_Ioo.preimage (Lorentz.Vector.coordCLM T₀).continuous, ?_, field_skew _,
    fun z hz => (hr z hz).diff_weight.continuousAt.continuousWithinAt,
    fun i j z hz => ((hr z hz).diff_inv i j).continuousAt.continuousWithinAt,
    fun _ => by simp [continuousOn_const], ?_⟩
  · intro y i j
    by_cases e : i = j
    · rw [e]
    · simp [chart_gi, inverse, diagonal, e, Ne.symm e]
  · intro i j z hz
    have hc : ContDiffAt ℝ 1 (fun y : SpaceTime 3 => f (y T₀)) z :=
      ((h z hz).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).fun_comp z (contDiffAt_coord T₀ 1 z)
    have hu : ContDiffAt ℝ 1 (fun y : SpaceTime 3 =>
        m * f (y T₀) 1 / f (y T₀) 0 ^ 2 * axial i j) z :=
      ((contDiffAt_const.mul (contDiffAt_pi.mp hc 1)).div
        ((contDiffAt_pi.mp hc 0).pow 2) (pow_ne_zero 2 (hp _ hz).1.ne')).mul contDiffAt_const
    exact hu.congr_of_eventuallyEq (density_near (hp _ hz) (h z hz).continuousAt m i j)

/-- Maxwell stationarity for arbitrary compactly supported tests on
the patch, without a symmetry restriction on the variations. -/
theorem stationary (hp : ∀ t ∈ Ioo a b, Physical (f t))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (m : ℝ) :
    Curved.stationary (patch a b) (Gravity.weight (chart f)) (chart f).ginvComp
      (field (potential m)) (fun _ _ => 0) := by
  apply (stationary_iff (action_regular hp hf m)).mpr
  intro z hz j
  rw [mul_zero]
  exact source_free (hp _ hz) ((hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
    (by decide)) m j

end PhyslibElectromagnetism.Curved.Bianchi
