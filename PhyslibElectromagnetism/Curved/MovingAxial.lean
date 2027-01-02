/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MovingMultipole
public import PhyslibElectromagnetism.Curved.NullMaxwell
public import PhyslibElectromagnetism.Curved.Charged
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Azimuthal current and the moving axial dipole

Use the point-current convention q dyⁱ/dσ per parameter interval
(with contravariant velocity) and the action convention
∂ᵢ(√−g Fⁱʲ) = −4π√−g Jʲ. Pairing the azimuthal current against an
axisymmetric test covector φ(u,v) U₁(θ) dφ gives the weight of the
axial dipole. Here U₁ = sin² θ. Both emission and measurement carry
the charge q.

For this one sector we form the retarded field on an observation
time slice and compute the radial Lorentz component after removing
the direct radial wavefront. Spatial components of dA use only the
restriction of A to that slice. The other harmonics and a spacetime
singular-field subtraction would be needed for the full force.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Worldline
open GeneralRelativity.Metrics.Spherical Interaction Angular Charged Filter
open scoped SpaceTime Topology

local notation "R" => (Sum.inr 0 : Idx)
local notation "P" => (Sum.inr 1 : Idx)
local notation "F" => (Sum.inr 2 : Idx)

variable {A B : ℝ ≃o ℝ} {M L τ i j : ℝ} {x : SpaceTime 3}

/-- Angular coefficient of a unit axial dipole in the weak Maxwell
pairing, before integrating over azimuth. -/
theorem dipole_norm :
    (∫ θ in (0:ℝ)..Real.pi, profile 1 θ * factor 1 θ) = 4/3 := by
  have hf (θ : ℝ) : factor 1 θ = Real.sin θ := by
    have hp : Angular.legendre 1 = fun x => x := by
      funext t
      simp [Angular.legendre, Angular.pair]
    simp [factor, hp]
  simp_rw [dipole, hf, show ∀ y : ℝ, y^2*y = y^(2*1+1) by intro y; ring]
  rw [integral_sin_pow_odd 1]
  norm_num

/-- Projection of the contravariant azimuthal current of a particle
of charge q, polar angle θ and angular rate ω. -/
def dipoleLoad (q θ ω : ℝ) := 3/2 * q * ω * profile 1 θ

/-- With the azimuthal integral 2π, the polar test norm and the
null-coordinate Jacobian, this radial impulse gives precisely the
point-current evaluation −4π q ω U₁(θ) φ(0,0). -/
theorem projected_source (hM : 0 < M) (a q θ ω : ℝ)
    {L N U W : ℝ} (hL : L < 0) (hN : N < 0) (hU : 0 < U) (hW : 0 < W)
    {φ φu φuv : ℝ × ℝ → ℝ} (ht : Test U W φ φu φuv) :
    -(2*Real.pi) * dipoleLoad q θ ω * (∫ t in (0:ℝ)..Real.pi, profile 1 t * factor 1 t) *
      (∫ u in L..U, ∫ v in N..W, green (barrier M 1) a u v *
        (4 * φuv (u,v) + barrier M 1 (a+(v-u)/2) * φ (u,v)) / 2) =
    -(4*Real.pi) * q * ω * profile 1 θ * φ (0,0) := by
  rw [weak (barrier_continuous hM 1) (barrier_bound hM (by decide : 0 < 1)) a hL hN hU hW ht,
    dipole_norm]
  unfold dipoleLoad
  ring

/-- Observation event in the null chart centred at the source event s,
at fixed time t(τ), with areal radius and angular coordinates from x. -/
def centred (A B : ℝ ≃o ℝ) (M τ s : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  let δ := phase M 1 (x R) - position A B τ
  ⟨fun k => if k = Sum.inl 0 then A τ-δ-A s
    else if k = R then B τ+δ-B s else x k⟩

/-- Axial covector on the time slice through τ. Use k = 0 for the
retarded signal and k = 1 to remove its direct Heaviside term. -/
def slice (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (M τ L k : ℝ) (x : SpaceTime 3) (j : Idx) :=
  if j = F then signal A B m (barrier M 1) τ k L
    (phase M 1 (x R) - position A B τ) * profile 1 (x P) else 0

/-- The full slice before subtraction is a superposition of the same
causal chart potentials verified in the vacuum Maxwell equations. -/
theorem superpose (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (M τ L : ℝ) (x : SpaceTime 3) (j : Idx) :
    slice A B m M τ L 0 x j = ∫ s in L..τ,
      m s * Chart.retarded M (position A B s) 1 (centred A B M τ s x) j := by
  by_cases hj : j = F
  · simp only [slice, hj, ite_true, convolution, Chart.retarded]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    simp [centred, mul_assoc]
  · simp [slice, hj, Chart.retarded]

/-- The weight along a particle trajectory. Here ω = dφ/dσ is taken
with respect to the same parameter as the null clocks. -/
def current (q : ℝ) (θ ω : ℝ → ℝ) (s : ℝ) := dipoleLoad q (θ s) (ω s)

/-- Radial covector component of q Fᵢⱼ uʲ from the regular axial
dipole at the particle, for a finite segment with timelike radial
projection. Only the measured azimuthal velocity contributes. -/
theorem dipole_force (hM : 0 < M) (hL : L < τ)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) (hi : 0 < i) (hj : 0 < j)
    (q : ℝ) {θ ω : ℝ → ℝ} (hθ : Continuous θ) (hω : Continuous ω)
    (hr : x R = radiusAt A B M τ) (hp : x P = θ τ) (u : Form) (hu : u F = ω τ) :
    q * contract u (field (slice A B (current q θ ω) M τ L 1) x R) =
      q * ω τ * Real.sin (θ τ)^2 * recoil A B (current q θ ω) (barrier M 1) τ L /
        (schwarzschild M).metricFn (radiusAt A B M τ) := by
  let m := current q θ ω
  have hc : Continuous m :=
    (continuous_const.mul hω).mul ((profile_smooth 1).continuous.comp hθ)
  let Y := fun r => signal A B m (barrier M 1) τ 1 L (phase M 1 r - position A B τ)
  have hd : HasDerivAt Y (recoil A B m (barrier M 1) τ L /
      (schwarzschild M).metricFn (radiusAt A B M τ)) (x R) := by
    rw [hr]
    exact regular_derivative hM (by decide) hc hL hA hB hi hj
  have he : DifferentiableAt ℝ (fun y : SpaceTime 3 => Y (y R)) x :=
    hd.differentiableAt.comp (g := Y) (f := fun y : SpaceTime 3 => y R) x
      (SpaceTime.differentiableAt_coord R x)
  have ha := profile_deriv 1 (x P)
  have hg : DifferentiableAt ℝ (fun y : SpaceTime 3 => profile 1 (y P)) x :=
    ha.differentiableAt.comp (g := profile 1) (f := fun y : SpaceTime 3 => y P) x
      (SpaceTime.differentiableAt_coord P x)
  rw [contract, Finset.sum_eq_single F]
  · simp only [field, curl, slice, ite_true, show R ≠ F by decide, ite_false, SpaceTime.deriv_const_at,
      sub_zero]
    change q * (u F * ∂_ R (fun y : SpaceTime 3 => Y (y R) * profile 1 (y P)) x) = _
    rw [SpaceTime.deriv_mul_at R he hg, SpaceTime.deriv_comp_coord _ _ R x hd,
      SpaceTime.deriv_comp_coord _ _ P x ha, hu, hp, dipole]
    simp [m]
    ring
  · intro k _ hk
    simp [field, curl, slice, hk, SpaceTime.deriv_const_at]
  · simp

end PhyslibElectromagnetism.Curved.NullGreen.Worldline
