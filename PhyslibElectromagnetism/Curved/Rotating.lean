/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Variation
public import PhyslibElectromagnetism.Curved.Orbits
public import PhyslibElectromagnetism.Curved.Charged
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Source-free Maxwell equations on a rotating charged background

Take the Kerr–Newman inverse metric and potential of GRKit and EMKit
(js/maxwell.js), changing the polar coordinate to u = cos θ. Thus the
coordinate volume density is Σ and gᵘᵘ = (1−u²)/Σ. The chart (t,r,u,φ)
uses G = c = 1 and signature (−,+,+,+). Use −1 < u < 1, Σ > 0 and Δ ≠ 0.
For example M = Q = a = 1, r = 4, u = 0 is regular. The identities are
local in any such chart. No distributional sources at the ring are treated.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Rotating

open SpaceTime
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

/-- Σ, in units of length squared. -/
def sigma (a r u : ℝ) := r^2 + a^2*u^2

/-- Δ in Boyer–Lindquist coordinates. -/
def delta (M a Q r : ℝ) := r^2 + a^2 - 2*M*r + Q^2

/-- Coordinate volume factor in the cosine chart. -/
def weight (a : ℝ) (x : SpaceTime 3) := sigma a (x R₁) (x U₂)

/-- Regular chart. Σ excludes the ring, Δ excludes both horizons. -/
def regular (M a Q : ℝ) (x : SpaceTime 3) : Prop :=
  weight a x ≠ 0 ∧ delta M a Q (x R₁) ≠ 0 ∧ 1 - x U₂ ^ 2 ≠ 0

/-- Sparse symmetric metric array with a single mixed tφ entry. -/
def block (tt tp pp rr uu : ℝ) (i j : Idx) :=
  if i = T₀ then if j = T₀ then tt else if j = P₃ then tp else 0
  else if i = P₃ then if j = T₀ then tp else if j = P₃ then pp else 0
  else if i = R₁ ∧ j = R₁ then rr else if i = U₂ ∧ j = U₂ then uu else 0

/-- The inverse Kerr–Newman metric. The mixed tφ entry remains finite
on a regular ergosurface because no component divides by gₜₜ. -/
def inverse (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block (-(B^2-a^2*D*Y)/(S*D)) (-a*(B-D)/(S*D)) ((D-a^2*Y)/(S*D*Y)) (D/S) (Y/S)

/-- Temporal component of the potential. -/
def timePart (a Q r u : ℝ) := -Q*r / sigma a r u

/-- Azimuthal component of the potential. -/
def phiPart (a Q r u : ℝ) := -a*(1-u^2) * timePart a Q r u

/-- Gauge potential −Qr/Σ (dt − a(1−u²)dφ). -/
def potential (a Q : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = T₀ then timePart a Q (x R₁) (x U₂)
  else if i = P₃ then phiPart a Q (x R₁) (x U₂) else 0

/-- The field profile Fᵣₜ. -/
def electric (a Q r u : ℝ) := Q*(r^2-a^2*u^2) / sigma a r u ^ 2

/-- The magnetic profile −Fᵤφ/(r²+a²). -/
def magnetic (a Q r u : ℝ) := 2*a*Q*r*u / sigma a r u ^ 2

/-- The (r,u) by (t,φ) block, zero outside this block. -/
def entries (rt ut rp up : ℝ) (i j : Idx) :=
  if i = R₁ then if j = T₀ then rt else if j = P₃ then rp else 0
  else if i = U₂ then if j = T₀ then ut else if j = P₃ then up else 0 else 0

/-- Antisymmetric tensor with the four indicated entries. -/
def mixed (rt ut rp up : ℝ) (i j : Idx) :=
  entries rt ut rp up i j - entries rt ut rp up j i

variable {M a Q r u : ℝ} {x : SpaceTime 3}

private theorem smooth (Q : ℝ) (h : weight a x ≠ 0) :
    ContDiffAt ℝ 2 (fun z : SpaceTime 3 => timePart a Q (z R₁) (z U₂)) x ∧
    ContDiffAt ℝ 2 (fun z : SpaceTime 3 => phiPart a Q (z R₁) (z U₂)) x := by
  have hr : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => z R₁) x :=
    (Lorentz.Vector.coordCLM R₁).contDiff.contDiffAt
  have hu : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => z U₂) x :=
    (Lorentz.Vector.coordCLM U₂).contDiff.contDiffAt
  have ht : ContDiffAt ℝ 2 (fun z : SpaceTime 3 => timePart a Q (z R₁) (z U₂)) x :=
    (contDiffAt_const.mul hr).div ((hr.pow 2).add (contDiffAt_const.mul (hu.pow 2))) h
  exact ⟨ht, (contDiffAt_const.mul (contDiffAt_const.sub (hu.pow 2))).mul ht⟩

/-- Homogeneous Maxwell equations follow from the C² potential wherever
Σ is nonzero. -/
theorem homogeneous (Q : ℝ) (h : weight a x ≠ 0) : closed (field (potential a Q)) x := by
  apply bianchi
  intro i
  by_cases hi : i = T₀
  · simpa [potential, hi] using (smooth Q h).1
  by_cases hj : i = P₃
  · simpa [potential, hj] using (smooth Q h).2
  simp [potential, hi, hj, contDiffAt_const]

private theorem dtime (Q : ℝ) (h : sigma a r u ≠ 0) :
    HasDerivAt (fun z => timePart a Q z u) (electric a Q r u) r ∧
    HasDerivAt (timePart a Q r) (a * magnetic a Q r u) u := by
  constructor
  · apply ((((hasDerivAt_id' r).const_mul (-Q)).div
      (((hasDerivAt_id' r).pow 2).add_const (a^2*u^2)) h)).congr_deriv
    simp only [electric, sigma, Pi.pow_apply]
    push_cast
    ring
  · apply ((hasDerivAt_const u (-Q*r)).div
      ((((hasDerivAt_id' u).pow 2).const_mul (a^2)).const_add (r^2)) h).congr_deriv
    simp only [magnetic, sigma, Pi.pow_apply]
    push_cast
    ring

private theorem dphi (Q : ℝ) (h : sigma a r u ≠ 0) :
    HasDerivAt (fun z => phiPart a Q z u) (-a*(1-u^2)*electric a Q r u) r ∧
    HasDerivAt (phiPart a Q r) (-(r^2+a^2)*magnetic a Q r u) u := by
  refine ⟨(dtime Q h).1.const_mul _, ?_⟩
  apply ((((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).pow 2)).const_mul (-a)).mul
    (dtime Q h).2).congr_deriv
  simp only [timePart, magnetic, Pi.pow_apply, Pi.sub_apply]
  push_cast
  field_simp
  unfold sigma
  ring

/-- Direct differentiation of A in both noncyclic directions. -/
theorem field_eq (Q : ℝ) (h : weight a x ≠ 0) :
    let f := electric a Q (x R₁) (x U₂)
    let b := magnetic a Q (x R₁) (x U₂)
    field (potential a Q) x =
      mixed f (a*b) (-a*(1 - x U₂ ^ 2)*f) (-(x R₁ ^ 2 + a^2)*b) := by
  intro f b
  have hS : sigma a (x R₁) (x U₂) ≠ 0 := h
  have hp (i j : Idx) : ∂_ i (fun z => potential a Q z j) x =
      entries f (a*b) (-a*(1 - x U₂ ^ 2)*f) (-(x R₁ ^ 2 + a^2)*b) i j := by
    by_cases hj : j = T₀
    · simp only [potential, hj, ite_true]
      rw [deriv_comp_coord_pair (timePart a Q) R₁ U₂ x (by decide)
        ((smooth Q h).1.differentiableAt (by decide)), (dtime Q hS).1.deriv, (dtime Q hS).2.deriv]
      fin_cases i <;> simp [entries, f, b]
    by_cases hk : j = P₃
    · simp only [potential, hk, Sum.inr_ne_inl, ite_false, ite_true]
      rw [deriv_comp_coord_pair (phiPart a Q) R₁ U₂ x (by decide)
        ((smooth Q h).2.differentiableAt (by decide)), (dphi Q hS).1.deriv, (dphi Q hS).2.deriv]
      fin_cases i <;> simp [entries, f, b]
    simp [potential, hj, hk, deriv_const_at, entries]
  funext i j
  exact congrArg₂ (· - ·) (hp i j) (hp j i)

private theorem sum_four (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f R₁ + f U₂ + f P₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

private theorem raise_mixed (S tt tp pp rr uu f g h k : ℝ) :
    (fun i j => S * raise (block tt tp pp rr uu) (mixed f g h k) i j) =
      mixed (S*rr*(tt*f + tp*h)) (S*uu*(tt*g + tp*k))
        (S*rr*(tp*f + pp*h)) (S*uu*(tp*g + pp*k)) := by
  funext i j
  simp only [raise, sum_four]
  simp [mixed, entries]
  fin_cases i <;> fin_cases j <;>
    simp [block] <;> ring

private theorem simplify_raise (S D Y B a f b : ℝ) (hS : S ≠ 0) (hd : D ≠ 0)
    (hy : Y ≠ 0) (he : S = B - a^2*Y) :
    (fun i j => S * raise
      (block (-(B^2-a^2*D*Y)/(S*D)) (-a*(B-D)/(S*D)) ((D-a^2*Y)/(S*D*Y)) (D/S) (Y/S))
      (mixed f (a*b) (-a*Y*f) (-B*b)) i j) =
      mixed (-B*f) (-a*Y*b) (-a*f) (-b) := by
  rw [raise_mixed]
  congr 1 <;> field_simp <;> rw [he] <;> ring

/-- The four nonzero components of Σ Fⁱʲ. All dependence on Δ cancels,
even for a general mass parameter. -/
theorem density (hx : regular M a Q x) :
    let f := electric a Q (x R₁) (x U₂)
    let b := magnetic a Q (x R₁) (x U₂)
    flux (weight a) (inverse M a Q) (field (potential a Q)) x =
      mixed (-(x R₁ ^ 2+a^2)*f) (-a*(1-x U₂ ^ 2)*b) (-a*f) (-b) := by
  intro f b
  unfold flux
  rw [field_eq Q hx.1]
  exact simplify_raise (weight a x) (delta M a Q (x R₁)) (1-x U₂^2) (x R₁^2+a^2) a f b
    hx.1 hx.2.1 hx.2.2 (by unfold weight sigma; ring)

private def profiles (a Q r u : ℝ) : Tensor :=
  let f := electric a Q r u
  let b := magnetic a Q r u
  mixed (-(r^2+a^2)*f) (-a*(1-u^2)*b) (-a*f) (-b)

private theorem regular_near (hx : regular M a Q x) : ∀ᶠ z in 𝓝 x, regular M a Q z := by
  have hr : ContinuousAt (fun z : SpaceTime 3 => z R₁) x :=
    (Lorentz.Vector.coordCLM R₁).continuous.continuousAt
  have hu : ContinuousAt (fun z : SpaceTime 3 => z U₂) x :=
    (Lorentz.Vector.coordCLM U₂).continuous.continuousAt
  have hs : ContinuousAt (weight a) x :=
    (hr.pow 2).add (continuousAt_const.mul (hu.pow 2))
  have hd : ContinuousAt (fun z : SpaceTime 3 => delta M a Q (z R₁)) x :=
    (((hr.pow 2).add continuousAt_const).sub (continuousAt_const.mul hr)).add continuousAt_const
  have hy : ContinuousAt (fun z : SpaceTime 3 => 1 - z U₂ ^ 2) x :=
    continuousAt_const.sub (hu.pow 2)
  exact (hs.eventually_ne hx.1).and ((hd.eventually_ne hx.2.1).and (hy.eventually_ne hx.2.2))

private theorem profiles_diff (Q : ℝ) (h : weight a x ≠ 0) (i j : Idx) :
    DifferentiableAt ℝ (fun z : SpaceTime 3 => profiles a Q (z R₁) (z U₂) i j) x := by
  have hr : DifferentiableAt ℝ (fun z : SpaceTime 3 => z R₁) x :=
    (Lorentz.Vector.coordCLM R₁).differentiableAt
  have hu : DifferentiableAt ℝ (fun z : SpaceTime 3 => z U₂) x :=
    (Lorentz.Vector.coordCLM U₂).differentiableAt
  have hs : DifferentiableAt ℝ (weight a) x :=
    (hr.pow 2).add (differentiableAt_const _ |>.mul (hu.pow 2))
  have hd := (hs.pow 2).inv (pow_ne_zero 2 h)
  have hf : DifferentiableAt ℝ (fun z : SpaceTime 3 => electric a Q (z R₁) (z U₂)) x := by
    simp only [electric, div_eq_mul_inv]
    exact (((hr.pow 2).sub ((hu.pow 2).const_mul (a^2))).const_mul Q).mul hd
  have hb : DifferentiableAt ℝ (fun z : SpaceTime 3 => magnetic a Q (z R₁) (z U₂)) x := by
    simp only [magnetic, div_eq_mul_inv]
    exact ((hr.const_mul (2*a*Q)).mul hu).mul hd
  fin_cases i <;> fin_cases j <;> simp [profiles, mixed, entries] <;> fun_prop

private theorem reduce_div (hx : regular M a Q x) (j : Idx) :
    divergence (flux (weight a) (inverse M a Q) (field (potential a Q))) x j =
      _root_.deriv (fun r => profiles a Q r (x U₂) R₁ j) (x R₁) +
      _root_.deriv (fun u => profiles a Q (x R₁) u U₂ j) (x U₂) := by
  have he (i : Idx) : (fun z => flux (weight a) (inverse M a Q) (field (potential a Q)) z i j)
      =ᶠ[𝓝 x] (fun z => profiles a Q (z R₁) (z U₂) i j) :=
    (regular_near hx).mono fun z hz => congrFun (congrFun (density hz) i) j
  unfold divergence
  simp_rw [fun i => deriv_congr_nhds i (he i), fun i => deriv_comp_coord_pair
    (fun r u => profiles a Q r u i j) R₁ U₂ x (by decide) (profiles_diff Q hx.1 i j) i]
  rw [sum_four]
  simp

private def slope (a Q r u : ℝ) :=
  2*Q*r*(3*a^2*u^2 - r^2) / sigma a r u ^ 3

private theorem profile_derivatives (Q : ℝ) (h : sigma a r u ≠ 0) :
    HasDerivAt (fun z => electric a Q z u) (slope a Q r u) r ∧
    HasDerivAt (magnetic a Q r) (-a * slope a Q r u) u := by
  have hr := (hasDerivAt_id' r).pow 2
  have hu := ((hasDerivAt_id' u).pow 2).const_mul (a^2)
  constructor
  · apply (((hr.sub_const (a^2*u^2)).const_mul Q).div
      ((hr.add_const (a^2*u^2)).pow 2) (pow_ne_zero 2 h)).congr_deriv
    simp only [slope, Pi.pow_apply]
    push_cast
    unfold sigma at *
    field_simp
    ring
  · apply (((hasDerivAt_id' u).const_mul (2*a*Q*r)).div
      ((hu.const_add (r^2)).pow 2) (pow_ne_zero 2 h)).congr_deriv
    simp only [slope, Pi.pow_apply]
    push_cast
    unfold sigma at *
    field_simp
    ring

private theorem vacuum (Q : ℝ) (h : sigma a r u ≠ 0) (j : Idx) :
    _root_.deriv (fun z => profiles a Q z u R₁ j) r +
    _root_.deriv (fun z => profiles a Q r z U₂ j) u = 0 := by
  obtain ⟨hf, hb⟩ := profile_derivatives Q h
  have h₁ := ((((hasDerivAt_id' r).pow 2).add_const (a^2)).neg).mul hf
  have h₂ := (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).pow 2)).const_mul (-a)).mul hb
  have e₁ : _root_.deriv (fun z => -(z^2+a^2) * electric a Q z u) r =
      -(2*r) * electric a Q r u + -(r^2+a^2)*slope a Q r u :=
    (h₁.congr_deriv (by simp)).deriv
  have e₂ : _root_.deriv (fun z => -a*(1-z^2) * magnetic a Q r z) u =
      (-a * -(2*u)) * magnetic a Q r u + (-a*(1-u^2))*(-a*slope a Q r u) :=
    (h₂.congr_deriv (by simp)).deriv
  have e₃ : _root_.deriv (fun z => -a * electric a Q z u) r = -a * slope a Q r u :=
    (hf.const_mul _).deriv
  have e₄ : _root_.deriv (fun z => -magnetic a Q r z) u = -(-a * slope a Q r u) :=
    hb.neg.deriv
  fin_cases j
  · change _root_.deriv (fun z => -(z^2+a^2) * electric a Q z u - 0) r +
      _root_.deriv (fun z => -a*(1-z^2) * magnetic a Q r z - 0) u = 0
    simp only [sub_zero, e₁, e₂]
    unfold electric magnetic slope
    field_simp
    unfold sigma
    ring
  · simp [profiles, mixed, entries]
  · simp [profiles, mixed, entries]
  · change _root_.deriv (fun z => -a * electric a Q z u - 0) r +
      _root_.deriv (fun z => -magnetic a Q r z - 0) u = 0
    simp only [sub_zero, e₃, e₄]
    ring

/-- Both source-free Maxwell equations on a regular Kerr–Newman chart.
In the divergence equation the two nontrivial component cancellations
are between radial and polar derivatives. -/
theorem maxwell (hx : regular M a Q x) :
    closed (field (potential a Q)) x ∧
    ∀ j, divergence (flux (weight a) (inverse M a Q) (field (potential a Q))) x j = 0 := by
  refine ⟨homogeneous Q hx.1, fun j => ?_⟩
  rw [reduce_div hx]
  exact vacuum Q hx.1 j

private theorem det_block (tt tp pp rr uu : ℝ) :
    (Matrix.of (block tt tp pp rr uu)).det = (tt*pp - tp^2) * rr * uu := by
  let e : Idx ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_reindex_self e, Matrix.det_succ_row_zero]
  have e₀ : e.symm 0 = T₀ := by decide
  have e₁ : e.symm 1 = R₁ := by decide
  have e₂ : e.symm 2 = U₂ := by decide
  have e₃ : e.symm 3 = P₃ := by decide
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, block, e₀, e₁, e₂, e₃, Fin.succAbove]
  ring

private theorem det_algebra (S D Y B a : ℝ) (hS : S ≠ 0) (hd : D ≠ 0)
    (hy : Y ≠ 0) (he : S = B - a^2*Y) :
    (-(B^2-a^2*D*Y)/(S*D) * ((D-a^2*Y)/(S*D*Y)) - (-a*(B-D)/(S*D))^2) *
      (D/S) * (Y/S) = -1/S^2 := by
  field_simp
  rw [he]
  ring

/-- The determinant of the inverse metric fixes the positive volume factor
as Σ on the regular chart. -/
theorem volume (hx : regular M a Q x) :
    (Matrix.of (inverse M a Q x)).det = -1 / weight a x ^ 2 ∧ 0 < weight a x := by
  constructor
  · unfold inverse
    rw [det_block]
    exact det_algebra (weight a x) (delta M a Q (x R₁)) (1-x U₂^2) (x R₁^2+a^2) a
      hx.1 hx.2.1 hx.2.2 (by unfold weight sigma; ring)
  · exact lt_of_le_of_ne (by unfold weight sigma; positivity) hx.1.symm

private theorem pair_block (tt tp pp rr uu : ℝ) (v : Form) :
    Charged.pair (block tt tp pp rr uu) v v =
      tt * v T₀ ^ 2 + 2 * tp * (v T₀ * v P₃) + pp * v P₃ ^ 2 +
        rr * v R₁ ^ 2 + uu * v U₂ ^ 2 := by
  simp only [Charged.pair, sum_four]
  simp [block]
  ring

/-- The same potential and inverse metric used in Maxwell's equations
give the charged orbit Hamiltonian. Under u = cos θ the polar covector
component changes by pθ = −sin θ pᵤ. Take 0 < θ < π in the physical chart.
The identity is algebraic and uses no division by a momentum. -/
theorem orbit_hamiltonian (M a Q q : ℝ) (p : Form) {θ : ℝ} (hx : x U₂ = Real.cos θ) :
    2 * Charged.hamiltonian q (inverse M a Q x) (potential a Q x) p =
      Orbits.ham M a Q q (-p T₀) (p P₃) (x R₁) (p R₁) θ (-Real.sin θ * p U₂) := by
  let v := p - q • potential a Q x
  have hY : 1 - x U₂ ^ 2 = Real.sin θ ^ 2 := by
    rw [hx]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hS : weight a x = Orbits.sigma a (x R₁) θ := by
    simp only [weight, sigma, hx, Orbits.sigma]
  have hD : delta M a Q (x R₁) = Orbits.delta M a Q (x R₁) := by
    unfold delta Orbits.delta
    ring
  have hW : x R₁ ^ 2 + a^2 - Orbits.delta M a Q (x R₁) = 2*M*x R₁ - Q^2 := by
    unfold Orbits.delta
    ring
  have ht : v T₀ = -(-p T₀ - q*Q*x R₁ / Orbits.sigma a (x R₁) θ) := by
    simp [v, potential, timePart, sigma, hx, Orbits.sigma]
    ring
  have hp : v P₃ = p P₃ - a * Real.sin θ ^ 2 * (q*Q*x R₁ / Orbits.sigma a (x R₁) θ) := by
    have hS₀ : sigma a (x R₁) (x U₂) = Orbits.sigma a (x R₁) θ := hS
    simp [v, potential, phiPart, timePart, hY, hS₀]
    ring
  have hr : v R₁ = p R₁ := by simp [v, potential]
  have hu : v U₂ = p U₂ := by simp [v, potential]
  change 2 * ((1/2 : ℝ) * Charged.pair _ v v) = _
  dsimp only [inverse, Orbits.ham]
  rw [pair_block, ht, hp, hr, hu, hY, hS, hD, hW]
  ring

end PhyslibElectromagnetism.Curved.Rotating
