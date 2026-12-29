/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Retarded
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Maxwell stress on a tube of fixed retarded distance

In flat spacetime, use the rest frame at the retarded event with Gaussian
charge q, c = 1 and signature (−,+,+,+). The spatial axes at each ray point
along increasing radius, polar angle and azimuth. The polar axis of the
sphere is the acceleration, with magnitude α and direction cosine z. The
side R = constant is parametrised by emission proper time and solid angle,
with area covector R² dR per unit proper time and solid angle. The time
component of dR contributes to the flux. No end caps are included.

The stress tensor uses the full retarded field of
`RadiationReaction.field_eq`. For R > 0 angular integration retains a term
proportional to the acceleration divided by R. The coefficient equals the
exterior Coulomb energy at the same radius. These calculations concern the
external field only and do not assign a value to the field on the worldline.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.RadiationReaction

open Slice Fluid Set Filter MeasureTheory
open scoped SpaceTime Topology

local notation "R₁" => (space 0)
local notation "Θ₂" => (space 1)
local notation "Φ₃" => (space 2)

/-- Normal covector of a constant retarded-distance surface, directed
outwards. It is not normalised to unit length. -/
def normal (R α z : ℝ) (i : Idx) :=
  if i = time then -(R*α*z) else if i = R₁ then 1+R*α*z else 0

/-- The normal comes from the gradient of the actual retarded distance,
including the change of the emission time along a ray. -/
theorem normal_eq {Y u : ℝ → Form} {τ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    {R α z : ℝ} (h : Emission Y u τ x R α z) (i : Idx) :
    ∂_ i (distance Y u τ) x = normal R α z i := by
  rw [distance_partial h, retarded_gradient h]
  by_cases ht : i = time
  · simp [ht, normal, time, space]
  by_cases hr : i = R₁
  · simp [normal, hr]
  simp [normal, ht, hr]

/-- Local area determinant per unit solid angle. The first column is
a surface tangent with dτ = 1 and dR = 0, the second is the crossing
vector and the last two are orthogonal angular displacements on the sphere.
Transport of the angular basis can contribute arbitrary transverse speeds. -/
theorem area (R α z : ℝ) (v J : Form) (ht : v time - v R₁ = 1)
    (hr : normal R α z time * v time + normal R α z R₁ * v R₁ = 0) :
    (Matrix.det (!![v time, J time, 0, 0; v R₁, J R₁, 0, 0;
      v Θ₂, J Θ₂, R, 0; v Φ₃, J Φ₃, 0, R] : Matrix (Fin 4) (Fin 4) ℝ)) =
      R^2 * (normal R α z time * J time + normal R α z R₁ * J R₁) := by
  have h₀ : normal R α z time = -(R*α*z) := by simp [normal]
  have h₁ : normal R α z R₁ = 1+R*α*z := by simp [normal, time, space]
  rw [h₀, h₁] at hr ⊢
  have hv : v R₁ = R*α*z := by linear_combination hr + (R*α*z) * ht
  have hvt : v time = 1+R*α*z := by linarith
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, hv, hvt]
  ring

/-- Outgoing four-momentum of the field per unit emission proper time
and solid angle. Both indices of the covariant stress are raised. -/
def crossing (R α z : ℝ) (F : Tensor) (j : Idx) :=
  R^2 * (if j = time then -1 else 1) *
    (-normal R α z time * stress eta eta F time j +
      normal R α z R₁ * stress eta eta F R₁ j)

/-- Energy rate per unit direction cosine, including the moving surface. -/
def sideEnergy (q R α z : ℝ) :=
  2 * Real.pi * crossing R α z (retarded q α R z) time

/-- Axial momentum rate per unit direction cosine, obtained by projecting
radial and polar momentum on the acceleration axis. -/
def sideAxial (q R α z : ℝ) :=
  let J := crossing R α z (retarded q α R z)
  2 * Real.pi * (z * J R₁ - Real.sqrt (1-z^2) * J Θ₂)

private theorem square_rest (q α R z : ℝ) :
    invariant eta (retarded q α R z) = -2 * (q / R^2)^2 := by
  simp only [invariant, raise, eta, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, retarded, time, space]
  ring

private theorem stress_components (q α R z : ℝ) :
    let F := retarded q α R z
    let f := q / R^2
    let b := q * α * Real.sqrt (1-z^2) / R
    let T := stress eta eta F
    T time time = (f^2 + 2*b^2)/(8*Real.pi) ∧
    T R₁ time = -(b^2)/(4*Real.pi) ∧
    T time R₁ = -(b^2)/(4*Real.pi) ∧
    T R₁ R₁ = (-f^2 + 2*b^2)/(8*Real.pi) ∧
    T time Θ₂ = f*b/(4*Real.pi) ∧
    T R₁ Θ₂ = -(f*b)/(4*Real.pi) ∧
    T time Φ₃ = 0 ∧ T R₁ Φ₃ = 0 := by
  simp only [stress, square_rest]
  simp [eta, Fintype.sum_sum_type, Fin.sum_univ_three, retarded, time, space]
  repeat' apply And.intro
  all_goals field_simp
  all_goals ring

/-- The moving surface adds an odd term to the power per unit cosine. -/
theorem energy_profile (q α : ℝ) {R z : ℝ} (hr : 0 < R) (hz : z ∈ Icc (-1) 1) :
    sideEnergy q R α z = q^2 * α^2 / 2 * (1-z^2) - q^2 * α * z / (4*R) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [hz.1, hz.2])
  obtain ⟨h1, h2, _⟩ := stress_components q α R z
  unfold sideEnergy crossing
  rw [h1, h2]
  simp [normal, time, space]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- Axial momentum profile. Both the Coulomb pressure and the transverse
stress enter the term of order 1/R. -/
theorem axial_profile (q α : ℝ) {R z : ℝ} (hr : 0 < R) (hz : z ∈ Icc (-1) 1) :
    sideAxial q R α z =
      z * (q^2 * α^2 / 2 * (1-z^2)) - q^2*z / (4*R^2) + q^2*α/(4*R) * (2-3*z^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [hz.1, hz.2])
  obtain ⟨_, _, h3, h4, h5, h6, _⟩ := stress_components q α R z
  dsimp only [sideAxial, crossing]
  rw [h3, h4, h5, h6]
  simp [normal, time, space]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The current through the tube is the contraction of the gradient of
retarded distance with the Maxwell stress of the differentiated potential. -/
theorem crossing_eq {Y u : ℝ → Form} {τ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    {R α z : ℝ} (h : Emission Y u τ x R α z) (q : ℝ) (j : Idx) :
    crossing R α z (retarded q α R z) j =
      R^2 * ∑ i, ∂_ i (distance Y u τ) x *
        raise eta (stress eta eta (field (lienardWiechert q Y u τ) x)) i j := by
  rw [field_eq h]
  simp_rw [normal_eq h]
  have hd (T : Tensor) (i : Idx) :
      raise eta T i j = (if i = time then -1 else 1) * (if j = time then -1 else 1) * T i j := by
    unfold raise
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [eta, ite_true]
    · intro b _ hb
      simp [eta, Ne.symm hb]
    · simp
    · intro a _ ha
      simp [eta, Ne.symm ha]
    · simp
  simp_rw [hd]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp [normal, crossing, time, space]
  split_ifs <;> ring

/-- Both transverse momentum components integrate to zero around each
latitude. The two coefficients are the meridional and azimuthal
projections. Rotating the transverse measurement axis changes them but
does not affect the cancellation. -/
theorem transverse_average (A B : ℝ) :
    (∫ φ in (0 : ℝ)..2*Real.pi, A*Real.cos φ - B*Real.sin φ) = 0 := by
  let P := fun φ => A*Real.sin φ + B*Real.cos φ
  have d (φ : ℝ) : HasDerivAt P (A*Real.cos φ - B*Real.sin φ) φ := by
    apply (((Real.hasDerivAt_sin φ).const_mul A).add
      ((Real.hasDerivAt_cos φ).const_mul B)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun φ _ => d φ) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [P]

/-- Exact rest energy flux from Maxwell stress on a positive-radius
tube. Radiation survives and the odd correction cancels. -/
theorem side_energy (q α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ z in (-1 : ℝ)..1, sideEnergy q R α z) = coefficient q * α^2 := by
  let c := q^2 * α^2 / 2
  let d := q^2 * α / (4*R)
  let P := fun z : ℝ => c*(z-z^3/3) - d*(z^2/2)
  have h (z : ℝ) : HasDerivAt P (c*(1-z^2) - d*z) z := by
    have hd := hasDerivAt_id' z
    apply (((hd.sub ((hd.pow 3).div_const 3)).const_mul c).sub
      (((hd.pow 2).div_const 2).const_mul d)).congr_deriv
    push_cast
    ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, c*(1-z^2) - d*z := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro z hz
      dsimp [c, d]
      rw [energy_profile q α hr hz]
      ring
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => h z) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by dsimp [P, c, coefficient]; ring

/-- Coulomb mass counterterm in units c = 1. -/
def coulombMass (q R : ℝ) := q^2 / (2*R)

/-- Exact longitudinal momentum rate at any positive R. The coefficient
is the exterior electrostatic energy and diverges as 1/R for q ≠ 0. -/
theorem side_axial (q α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ z in (-1 : ℝ)..1, sideAxial q R α z) = coulombMass q R * α := by
  let c := q^2 * α^2 / 2
  let d := q^2 / (4*R^2)
  let e := q^2 * α / (4*R)
  let P := fun z : ℝ => c*(z^2/2-z^4/4) - d*(z^2/2) + e*(2*z-z^3)
  have h (z : ℝ) : HasDerivAt P (z*(c*(1-z^2)) - d*z + e*(2-3*z^2)) z := by
    have hd := hasDerivAt_id' z
    have hh := (hd.pow 2).div_const 2
    apply ((((hh.sub ((hd.pow 4).div_const 4)).const_mul c).sub (hh.const_mul d)).add
      (((hd.const_mul 2).sub (hd.pow 3)).const_mul e)).congr_deriv
    push_cast
    ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, z*(c*(1-z^2)) - d*z + e*(2-3*z^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro z hz
      dsimp [c, d, e]
      rw [axial_profile q α hr hz]
      ring
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => h z) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by dsimp [P, e, coulombMass]; ring

/-- The rest-frame energy and axial momentum fluxes assembled in the
four-velocity and acceleration directions. At a = 0 the second integral is
zero and the quotient a/|a| is taken to be zero. -/
def tubeFlux (q R : ℝ) (v a : Form) (i : Idx) :=
  let α := Real.sqrt (mink a a)
  (∫ z in (-1 : ℝ)..1, sideEnergy q R α z) * v i +
    (∫ z in (-1 : ℝ)..1, sideAxial q R α z) * (a i / α)

/-- Covariant tube flux at any regular event with future unit velocity
and a = du/dτ. It includes the radiation and a Coulomb term. -/
theorem tube_flux (q : ℝ) {R t : ℝ} (hr : 0 < R) {u a : ℝ → Form}
    (h : ProperAt u a t) (i : Idx) :
    tubeFlux q R (u t) (a t) i =
      power q (a t) * u t i + coulombMass q R * a t i := by
  dsimp only [tubeFlux]
  rw [side_energy q _ hr, side_axial q _ hr, Real.sq_sqrt (acceleration_nonneg h), power]
  by_cases ha : a t = 0
  · simp [ha]
  have hα := Real.sqrt_pos.mpr (acceleration_pos h ha)
  field_simp

/-- Electrostatic energy per unit radius for a stationary source. The
angular factor is the area of the sphere. -/
def shell (q r : ℝ) :=
  4 * Real.pi * r^2 * stress eta eta (retarded q 0 r 0) time time

/-- Annular electrostatic energy directly from the Maxwell stress. -/
theorem annulus (q : ℝ) {R S : ℝ} (hR : 0 < R) (hS : R ≤ S) :
    (∫ r in R..S, shell q r) = coulombMass q R - coulombMass q S := by
  have eq (r : ℝ) (hr : 0 < r) : shell q r = q^2/(2*r^2) := by
    rw [shell, (stress_components q 0 r 0).1]
    field_simp
    ring
  have h (r : ℝ) (hr : r ∈ uIcc R S) : 0 < r := by
    rw [uIcc_of_le hS] at hr
    exact hR.trans_le hr.1
  have d (r : ℝ) (hr : r ∈ uIcc R S) :
      HasDerivAt (fun x => -coulombMass q x) (q^2/(2*r^2)) r := by
    have hp := h r hr
    apply ((hasDerivAt_const r (q^2)).div ((hasDerivAt_id' r).const_mul 2)
      (show 2*r ≠ 0 by positivity)).neg.congr_deriv
    field_simp
    ring
  have hi : ContinuousOn (fun x => q^2/(2*x^2)) (uIcc R S) :=
    continuousOn_const.div (by fun_prop) (fun r hr => by have := h r hr; positivity)
  calc
    _ = ∫ r in R..S, q^2/(2*r^2) := intervalIntegral.integral_congr (fun r hr => eq r (h r hr))
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi.intervalIntegrable]
      ring

/-- The complete exterior Coulomb energy is exactly the inertial
coefficient in the tube flux. -/
theorem exterior_energy (q : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun S => ∫ r in R..S, shell q r) atTop (𝓝 (coulombMass q R)) := by
  have h : Tendsto (fun S => coulombMass q S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have H := (tendsto_const_nhds (x := coulombMass q R)).sub h
  rw [sub_zero] at H
  exact H.congr' ((eventually_ge_atTop R).mono fun _ hS => (annulus q hR hS).symm)

/-- A linear observation of the three-dimensional angular flux. The
coefficients c₀,c₁,c₂,c₃ act on rest-frame energy and on the two transverse
and axial momenta in fixed Cartesian axes. The three components of J itself
are in the rotating spherical basis. -/
def projectRay (c : Form) (J : Form) (z φ : ℝ) :=
  let h := Real.sqrt (1-z^2)
  let k := h * J R₁ + z * J Θ₂
  let A := c R₁ * k + c Θ₂ * J Φ₃
  let B := c R₁ * J Φ₃ - c Θ₂ * k
  c time * J time + c Φ₃ * (z * J R₁ - h * J Θ₂) +
    (A * Real.cos φ - B * Real.sin φ)

private theorem latitude (c : Form) (q R α z : ℝ) :
    (∫ φ in (0 : ℝ)..2*Real.pi,
      projectRay c (crossing R α z (retarded q α R z)) z φ) =
      c time * sideEnergy q R α z + c Φ₃ * sideAxial q R α z := by
  let J := crossing R α z (retarded q α R z)
  let h := Real.sqrt (1-z^2)
  let k := h * J R₁ + z * J Θ₂
  let A := c R₁ * k + c Θ₂ * J Φ₃
  let B := c R₁ * J Φ₃ - c Θ₂ * k
  let C := c time * J time + c Φ₃ * (z * J R₁ - h * J Θ₂)
  change (∫ φ in (0 : ℝ)..2*Real.pi, C + (A * Real.cos φ - B * Real.sin φ)) = _
  have hi : IntervalIntegrable (fun φ => A*Real.cos φ - B*Real.sin φ) volume 0 (2*Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, transverse_average,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, C, h, J, sideEnergy, sideAxial]
  ring

/-- Angular integration of the full current in any fixed inertial
component. Only two entries of a rest-to-laboratory frame row c matter.
It sends the rest time axis to u and the axial acceleration to a. Its
other two entries cancel, without imposing a preferred transverse basis. -/
theorem frame_flux (q : ℝ) {R t : ℝ} (hr : 0 < R) {u a : ℝ → Form}
    (h : ProperAt u a t) (i : Idx) (c : Form) (ht : c time = u t i)
    (ha : c Φ₃ * Real.sqrt (mink (a t) (a t)) = a t i) :
    let α := Real.sqrt (mink (a t) (a t))
    (∫ z in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..2*Real.pi,
      projectRay c (crossing R α z (retarded q α R z)) z φ) = tubeFlux q R (u t) (a t) i := by
  intro α
  have he : ContinuousOn (sideEnergy q R α) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ContinuousOn.congr (f := fun z => q^2 * α^2 / 2 * (1-z^2) - q^2 * α * z / (4*R))
      (by fun_prop) (fun _ hz => energy_profile q α hr hz)
  have hp : ContinuousOn (sideAxial q R α) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ContinuousOn.congr (f := fun z =>
      z * (q^2 * α^2 / 2 * (1-z^2)) - q^2*z / (4*R^2) + q^2*α/(4*R) * (2-3*z^2))
      (by fun_prop) (fun _ hz => axial_profile q α hr hz)
  simp_rw [latitude]
  rw [intervalIntegral.integral_add (he.intervalIntegrable.const_mul _)
    (hp.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, side_energy q α hr, side_axial q α hr,
    tube_flux q hr h, power, ht, ← ha]
  dsimp only [α]
  rw [Real.sq_sqrt (acceleration_nonneg h)]
  ring

end PhyslibElectromagnetism.Curved.RadiationReaction
