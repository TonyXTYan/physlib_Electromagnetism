/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Associated
public import PhyslibElectromagnetism.Curved.HodgeSphere
import Mathlib.Tactic.FinCases

/-!
# Magnetic vector spherical harmonics as Maxwell potentials

On a static spherical spacetime with G = c = 1, signature (−,+,+,+)
and coordinates (t,r,θ,φ), use the angular covector

  (P / sin θ) ∂φY dθ − Q Y dφ,

where P = Pₗᵏ(cos θ), Q = sin θ ∂θP and Y = cos(kφ + δ). This is the
angular dual of the gradient, with sign fixed by the axisymmetric
potential in Multipole. Compute the two-form from this potential, then
raise its indices and multiply by the invariant measure. The chart
excludes the poles. The radial equation is not used in these steps.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Angular Scattering

variable {x : SpaceTime 3} {S : StaticSphericalMetric}

/-- Separated product in the four spherical coordinates. -/
def separated (a b c d : ℝ → ℝ) (x : SpaceTime 3) :=
  a (x t₀) * b (radius x) * c (polar x) * d (x φ₃)

/-- Differentiate all four factors using Physlib coordinate derivatives. -/
theorem partial_eq {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ}
    (ha : HasDerivAt a a' (x t₀)) (hb : HasDerivAt b b' (radius x))
    (hc : HasDerivAt c c' (polar x)) (hd : HasDerivAt d d' (x φ₃)) (i : Idx) :
    ∂_ i (separated a b c d) x =
      ((a' * (if i = t₀ then 1 else 0) * b (radius x) +
        a (x t₀) * (b' * (if i = r₁ then 1 else 0))) * c (polar x) +
      a (x t₀) * b (radius x) * (c' * (if i = θ₂ then 1 else 0))) * d (x φ₃) +
      a (x t₀) * b (radius x) * c (polar x) * (d' * (if i = φ₃ then 1 else 0)) := by
  have da : DifferentiableAt ℝ (fun y : SpaceTime 3 => a (y t₀)) x :=
    ha.differentiableAt.comp x (differentiableAt_coord t₀ x)
  have db : DifferentiableAt ℝ (fun y : SpaceTime 3 => b (y r₁)) x :=
    hb.differentiableAt.comp x (differentiableAt_coord r₁ x)
  have dc : DifferentiableAt ℝ (fun y : SpaceTime 3 => c (y θ₂)) x :=
    hc.differentiableAt.comp x (differentiableAt_coord θ₂ x)
  have dd : DifferentiableAt ℝ (fun y : SpaceTime 3 => d (y φ₃)) x :=
    hd.differentiableAt.comp x (differentiableAt_coord φ₃ x)
  unfold separated radius polar
  rw [deriv_mul_at i (f := fun y => a (y t₀) * b (y r₁) * c (y θ₂)) ((da.mul db).mul dc) dd,
    deriv_mul_at i (f := fun y => a (y t₀) * b (y r₁)) (da.mul db) dc,
    deriv_mul_at i da db, deriv_comp_coord _ _ t₀ x ha,
    deriv_comp_coord _ _ r₁ x hb, deriv_comp_coord _ _ θ₂ x hc, deriv_comp_coord _ _ φ₃ x hd]

variable (l k : ℕ) (δ : ℝ) (m : Mode)

/-- Angular potential with an arbitrary azimuthal phase. -/
def potential (x : SpaceTime 3) (i : Idx) :=
  if i = θ₂ then separated m.T m.R (fun θ => P l k θ / Real.sin θ) (Angular.slope k δ) x
  else if i = φ₃ then -separated m.T m.R (Q l k) (phase k δ) x
  else 0

/-- Order zero and zero phase recover the existing axial potential. -/
theorem axisymmetric :
    potential l 0 0 m = Multipole.potential l m := by
  funext x i
  fin_cases i <;> simp [potential, Multipole.potential, separated, product,
    phase, Angular.slope, Q, associated]

/-- Component regularity of the four-potential near a regular latitude. -/
theorem smooth (hr : ContDiffAt ℝ 2 m.R (radius x)) (hs : Real.sin (polar x) ≠ 0) (i : Idx) :
    ContDiffAt ℝ 2 (fun z => potential l k δ m z i) x := by
  have tr := (m.time.comp (contDiff_coord t₀ 2)).contDiffAt.mul
    (hr.comp x (contDiffAt_coord r₁ 2 x))
  have a := assoc_smooth l k 2 hs
  have d := phase_smooth k δ 2
  have θ := contDiffAt_coord θ₂ 2 x
  have φ := contDiff_coord φ₃ 2
  unfold potential
  split_ifs
  · exact (tr.mul ((a.1.div Real.contDiff_sin.contDiffAt hs).comp x θ)).mul
      (d.2.comp φ).contDiffAt
  · exact ((tr.mul (a.2.comp x θ)).mul (d.1.comp φ).contDiffAt).neg
  · exact contDiffAt_const

/-- Sparse skew array with no time-radial entry. -/
def skew (tθ tφ rθ rφ θφ : ℝ) (i j : Idx) :=
  let A (u v : Idx) :=
    if v = θ₂ then if u = t₀ then tθ else if u = r₁ then rθ else 0
    else if v = φ₃ then if u = t₀ then tφ else if u = r₁ then rφ
      else if u = θ₂ then θφ else 0
    else 0
  A i j - A j i

/-- The actual dA. The angular component is λ sin θ times the scalar
harmonic, where λ = ℓ(ℓ+1), independently of k. -/
theorem two_form (hr : DifferentiableAt ℝ m.R (radius x))
    (hs : Real.sin (polar x) ≠ 0) :
    field (potential l k δ m) x =
      skew (separated (deriv m.T) m.R (fun θ => P l k θ / Real.sin θ) (Angular.slope k δ) x)
        (-separated (deriv m.T) m.R (Q l k) (phase k δ) x)
        (separated m.T (deriv m.R) (fun θ => P l k θ / Real.sin θ) (Angular.slope k δ) x)
        (-separated m.T (deriv m.R) (Q l k) (phase k δ) x)
        (separated m.T m.R (fun θ => eigen l * Real.sin θ * P l k θ) (phase k δ) x) := by
  have ht := (m.time.differentiable (by decide) (x t₀)).hasDerivAt
  have a := assoc_system l k hs
  have b := phase_system k δ (x φ₃)
  have ha := partial_eq ht hr.hasDerivAt (a.1.fun_div (Real.hasDerivAt_sin _) hs) b.2
  have hb := partial_eq ht hr.hasDerivAt a.2 b.1
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [field, curl, potential, skew, deriv_const_at, deriv_neg_at, ha, hb]
  all_goals unfold separated
  all_goals ring

/-- Nonzero upper triangle of the density √(−det g) Fⁱʲ. -/
def density (S : StaticSphericalMetric) (x : SpaceTime 3) :=
  let A := fun r => m.R r / S.metricFn r
  let B := fun θ => Q l k θ / Real.sin θ
  let C := fun r => m.R r / r^2
  skew (-separated (deriv m.T) A (P l k) (Angular.slope k δ) x)
    (separated (deriv m.T) A B (phase k δ) x)
    (separated m.T (m.momentum S) (P l k) (Angular.slope k δ) x)
    (-separated m.T (m.momentum S) B (phase k δ) x)
    (separated m.T C (fun θ => eigen l * P l k θ) (phase k δ) x)

/-- Computing the coordinate density in the positively oriented polar chart. -/
theorem flux_eq (hr : DifferentiableAt ℝ m.R (radius x))
    (hx : x ∈ regular S) (hs : 0 < Real.sin (polar x)) :
    flux Radial.weight (ginvComp S) (field (potential l k δ m)) x =
      density l k δ m S x := by
  funext i j
  rw [flux, raised, two_form l k δ m hr hs.ne']
  have h := hx.1
  have f := hx.2.1
  fin_cases i <;> fin_cases j <;>
    simp [Radial.weight, abs_of_pos hs, density, skew, separated, Mode.momentum] <;>
    field_simp

end PhyslibElectromagnetism.Curved.SphericalWave
