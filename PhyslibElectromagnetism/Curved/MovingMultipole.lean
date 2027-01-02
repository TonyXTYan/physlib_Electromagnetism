/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullWorldline
public import PhyslibElectromagnetism.Curved.SchwarzschildGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving radial multipole sources in Schwarzschild

Fix an electromagnetic radiative degree ℓ > 0. The weight m is the
coefficient of a radial point source per unit parameter in the reduced
equation, integrated over a finite interval. Its relation to a full
four-current depends on the multipole projection. The subtraction here
is the direct part of this one-dimensional propagator. A sum over
angular modes and a four-dimensional singular-field prescription
would be additional steps.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Worldline
open GeneralRelativity.Metrics.Spherical Interaction Set Filter
open scoped Topology

/-- Coordinate time reconstructed from the null clocks. -/
def time (A B : ℝ ≃o ℝ) (s : ℝ) := (A s + B s)/2

/-- Source in areal radius, with the given tortoise trajectory. -/
def radiusAt (A B : ℝ ≃o ℝ) (M s : ℝ) := areal M (position A B s)

/-- A constant positive null-coordinate speed, with arbitrary origin.
A pair of these clocks gives trajectories with any constant radial
tortoise speed strictly below the speed of light. -/
def affine (a v : ℝ) (hv : 0 < v) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ v hv).trans (OrderIso.addLeft a)

/-- The affine family realises every admissible rate. -/
theorem affine_rate (a v : ℝ) (hv : 0 < v) (s : ℝ) :
    HasDerivAt (affine a v hv) v s := by
  change HasDerivAt (fun t => a + v*t) v s
  simpa only [mul_one] using (((hasDerivAt_id' s).const_mul v).const_add a)

variable {A B : ℝ ≃o ℝ} {M τ i j v L : ℝ} {m : ℝ → ℝ} {l : ℕ}

/-- Positive clock rates imply an actual timelike radial trajectory
in the Schwarzschild metric. -/
theorem timelike (hM : 0 < M) (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ)
    (hi : 0 < i) (hj : 0 < j) :
    let f := (schwarzschild M).metricFn (radiusAt A B M τ)
    (-f) * deriv (time A B) τ ^ 2 + f⁻¹ * deriv (radiusAt A B M) τ ^ 2 =
      -f * i * j ∧ -f * i * j < 0 := by
  have ht : HasDerivAt (time A B) ((i+j)/2) τ := (hA.add hB).div_const 2
  have hx : HasDerivAt (position A B) ((j-i)/2) τ := (hB.sub hA).div_const 2
  have hr : HasDerivAt (radiusAt A B M)
      ((schwarzschild M).metricFn (radiusAt A B M τ) * ((j-i)/2)) τ :=
    (areal_deriv hM _).comp τ hx
  have hp : 0 < (schwarzschild M).metricFn (radiusAt A B M τ) :=
    Multipole.exterior_lapse hM (areal_spec hM _).1
  dsimp only
  rw [ht.deriv, hr.deriv]
  constructor
  · field_simp
    ring
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hi) hj

/-- The unsubtracted moving signal equals the convolution of the
Schwarzschild impulse response on the simultaneous spatial slice. -/
theorem history (hM : 0 < M) (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (l : ℕ) (τ L r : ℝ) :
    signal A B m (barrier M l) τ 0 L r =
      ∫ s in L..τ, m s * response M l (radiusAt A B M s)
        (areal M (position A B τ+r)) (time A B τ - time A B s) := by
  rw [convolution]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [response, radiusAt]
  rw [(areal_spec hM _).2, (areal_spec hM _).2]
  congr 2 <;> unfold position time <;> ring

/-- Difference of the outer and inner derivatives with respect to
tortoise displacement at the source. -/
def jump (f : ℝ → ℝ) := derivWithin f (Ioi 0) 0 - derivWithin f (Iio 0) 0

/-- In coordinate-time parametrisation the moving delta source produces
the jump −m/(1−v²), where v = dx/dt. The smooth history cancels. -/
theorem moving_jump (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hL : L < τ)
    (hA : HasDerivAt A (1-v) τ) (hB : HasDerivAt B (1+v) τ) (hv : |v| < 1) :
    jump (signal A B m (barrier M l) τ 0 L) = -m τ / (1-v^2) := by
  obtain ⟨hlv,hvu⟩ := abs_lt.mp hv
  have hi : 0 < 1-v := by linarith
  have hj : 0 < 1+v := by linarith
  have hn : 0 < 1-v^2 := by nlinarith
  obtain ⟨h₁,h₂⟩ := slopes (barrier_continuous hM l) (barrier_bound hM hl)
    hm hL hA hB hi hj 0
  rw [jump, h₁.derivWithin (uniqueDiffWithinAt_Iio _),
    h₂.derivWithin (uniqueDiffWithinAt_Ioi _)]
  field_simp
  ring

/-- With the direct wave removed, differentiation at the moving charge
is two-sided. In areal coordinates it equals the integrated tortoise
derivative divided by f, including the correct redshift factor. -/
theorem regular_derivative (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hL : L < τ)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) (hi : 0 < i) (hj : 0 < j) :
    HasDerivAt (fun r => signal A B m (barrier M l) τ 1 L (phase M 1 r - position A B τ))
      (recoil A B m (barrier M l) τ L / (schwarzschild M).metricFn (radiusAt A B M τ))
      (radiusAt A B M τ) := by
  have hd := subtract_direct (barrier_continuous hM l) (barrier_bound hM hl) hm hL hA hB hi hj
  have he : phase M 1 (radiusAt A B M τ) - position A B τ = 0 :=
    sub_eq_zero.mpr (areal_spec hM _).2
  rw [← he] at hd
  have h := (phase_deriv (ω := 1) hM (areal_spec hM (position A B τ)).1).sub_const (position A B τ)
  apply (hd.comp (h := fun t => phase M 1 t - position A B τ) (radiusAt A B M τ) h).congr_deriv
  unfold radiusAt
  ring

end PhyslibElectromagnetism.Curved.NullGreen.Worldline
