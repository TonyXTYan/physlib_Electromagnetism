/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Lorentz motion in uniform crossed fields

In right-handed Cartesian axes take prescribed fields **E** = (0,E,0) V/m
and **B** = (0,0,B) T. A nonrelativistic test particle has charge q in C
and positive mass m in kg. The drift u = E/B in m/s is independent of q.
Write ω = q B/m in rad/s, retaining its sign. For ω > 0 the relative
velocity turns from +x towards −y. Time t is in seconds. The constants
a,b are the initial velocity components relative to the drift, in m/s.

The explicit functions are smooth. There are no self-fields, collisions
or radiation reaction. Setting E = 0 recovers pure magnetic gyration.
-/

@[expose] public section

noncomputable section

namespace PhyslibElectromagnetism.Lorentz

open Real

/-- Laboratory x velocity for drift u and signed angular frequency ω. -/
def vx (u a b ω t : ℝ) : ℝ := u + a * cos (ω*t) + b * sin (ω*t)

/-- Laboratory y velocity for signed angular frequency ω. -/
def vy (a b ω t : ℝ) : ℝ := b * cos (ω*t) - a * sin (ω*t)

/-- The relative velocity starts at (a,b). -/
theorem initial (u a b ω : ℝ) :
    vx u a b ω 0 = u + a ∧ vy a b ω 0 = b := by
  simp [vx, vy]

/-- The speed in the drifting frame is constant for every time and either
sign of the angular frequency. -/
theorem speed_sq (u a b ω t : ℝ) :
    (vx u a b ω t - u)^2 + (vy a b ω t)^2 = a^2 + b^2 := by
  unfold vx vy
  calc
    _ = (a^2 + b^2) * (sin (ω*t)^2 + cos (ω*t)^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

/-- The planar acceleration is the signed quarter-turn of the relative
velocity, scaled by ω. -/
theorem acceleration (u a b ω t : ℝ) :
    HasDerivAt (vx u a b ω) (ω * vy a b ω t) t ∧
    HasDerivAt (vy a b ω) (-ω * (vx u a b ω t - u)) t := by
  have h := (hasDerivAt_id' t).const_mul ω
  constructor
  · exact (((h.cos.const_mul a).const_add u).add (h.sin.const_mul b)).congr_deriv
      (by unfold vy; ring)
  · exact ((h.cos.const_mul b).sub (h.sin.const_mul a)).congr_deriv
      (by unfold vx; ring)

/-- For m > 0 and B ≠ 0 the explicit velocities solve m v' = q(E + v × B).
The axial velocity w is constant. No restriction on the sign of q or E. -/
theorem lorentz_equation (m q E B a b w t : ℝ) (hm : 0 < m) (hB : B ≠ 0) :
    let u := E / B
    let ω := q * B / m
    HasDerivAt (vx u a b ω) (q * (vy a b ω t * B) / m) t ∧
    HasDerivAt (vy a b ω) (q * (E - vx u a b ω t * B) / m) t ∧
    HasDerivAt (fun _ : ℝ => w) 0 t := by
  intro u ω
  obtain ⟨hx, hy⟩ := acceleration u a b ω t
  refine ⟨hx.congr_deriv ?_, hy.congr_deriv ?_, hasDerivAt_const t w⟩
  · dsimp [ω]
    ring
  · dsimp [u, ω]
    field_simp
    ring

/-- For nonzero ω these displacements from the initial point have the
prescribed velocity. The guiding centre advances at speed u along x. -/
theorem orbit (u a b w ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun s => u*s + (b - vy a b ω s) / ω) (vx u a b ω t) t ∧
    HasDerivAt (fun s => (vx u a b ω s - (u + a)) / ω) (vy a b ω t) t ∧
    HasDerivAt (fun s => w*s) w t := by
  obtain ⟨hx, hy⟩ := acceleration u a b ω t
  refine ⟨(((hasDerivAt_id' t).const_mul u).add
    ((hy.const_sub b).div_const ω)).congr_deriv ?_,
    ((hx.sub_const (u + a)).div_const ω).congr_deriv ?_,
    ((hasDerivAt_id' t).const_mul w).congr_deriv (mul_one w)⟩
  · field_simp
    ring
  · field_simp

/-- For ω ≠ 0 the transverse displacement lies on a circle about the moving
centre (u t + b/ω, −a/ω), with squared radius (a²+b²)/ω² in m². -/
theorem radius_sq (u a b ω t : ℝ) (hω : ω ≠ 0) :
    let x := u*t + (b - vy a b ω t) / ω
    let y := (vx u a b ω t - (u + a)) / ω
    (x - (u*t + b/ω))^2 + (y - (-a/ω))^2 = (a^2 + b^2) / ω^2 := by
  dsimp only
  field_simp
  calc
    _ = (vx u a b ω t - u)^2 + (vy a b ω t)^2 := by ring
    _ = _ := speed_sq u a b ω t

end PhyslibElectromagnetism.Lorentz
