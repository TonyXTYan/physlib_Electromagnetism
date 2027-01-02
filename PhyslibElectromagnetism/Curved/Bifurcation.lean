/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Horizon
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bifurcation chart at either simple Kerr–Newman horizon

Use the exponential coordinate of GRKitChecks.Kruskal on the advanced
side and a linear radial product, so that no inverse special function
is needed. In the order (V,U,u,φ), set r = h + UV, u = cos θ,
v = log |V| / κ and ψ = φ + Ωv, where κ = (h−M)/(h²+a²).
U and V have independent signs. Unlike the advanced chart, this chart
contains U = V = 0. It is not asserted that both coordinate functions
are optical functions away from the horizons for nonzero spin.

Use (−,+,+,+), G = c = 1 and Gaussian charge. The formulae contain
neither 1/U nor 1/V. Subtract the constant horizon value of A(χ)
before passing to the new gauge. See the overlap proof for the
pullback from the advanced solution.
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

/-- Horizon hypotheses for a bifurcation chart. A double root has
zero surface gravity and requires a different construction. -/
structure Simple (M a Q h : ℝ) : Prop where
  root : delta M a Q h = 0
  slope : h - M ≠ 0
  radius : h^2 + a^2 ≠ 0

/-- Signed radial offset. -/
def offset (x : SpaceTime 3) := x U₁ * x V₀

/-- Radius, with no restriction to the positive sheet. -/
def radius (h : ℝ) (x : SpaceTime 3) := h + offset x

/-- Σ on the bifurcation chart. -/
def scale (a h : ℝ) (x : SpaceTime 3) := sigma a (radius h x) (x Z₂)

/-- Away from the ring and the coordinate axes. -/
def valid (a h : ℝ) (x : SpaceTime 3) : Prop :=
  scale a h x ≠ 0 ∧ 1 - x Z₂ ^ 2 ≠ 0

/-- Δ factors by UV without a choice of sign of the root. -/
theorem factor (H : Simple M a Q h) (x : SpaceTime 3) :
    delta M a Q (radius h x) = offset x * (offset x + 2*(h-M)) := by
  have hh := H.root
  unfold radius delta
  unfold delta at hh
  linear_combination hh

/-- Components of the rotating bifurcation metric, expressed using
the analytic coefficient functions of r and u. -/
def coefficients (d a S B L Y U V : ℝ) : Tensor :=
  let z := U*V
  let D := z*(z+2*d)
  let n := (S-z*L)/d
  let p := a*L/d
  frame (U^2 * (2*n*L - n^2 + Y*p^2)/S) n
    (U*Y*(a*((z+2*d)*n-S) + B*p)/S) 0 (-a*Y*V) (S/Y) (Y*(B^2-a^2*D*Y)/S)

/-- Covariant metric continued through the two branches and their intersection. -/
def bridge (M a h : ℝ) (x : SpaceTime 3) : Tensor :=
  let r := radius h x
  coefficients (h-M) a (scale a h x) (r^2+a^2) (r+h) (1-x Z₂ ^ 2) (x U₁) (x V₀)

/-- A regular electromagnetic potential across the bifurcation surface. -/
def gaugeField (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  let r := radius h x
  if i = V₀ then Q*x U₁*(h*r - a^2*x Z₂ ^ 2)/((h-M)*scale a h x)
  else if i = P₃ then Q*r*a*(1 - x Z₂ ^ 2)/scale a h x else 0

private theorem det_frame (vv vr vp rr rp uu pp : ℝ) :
    (Matrix.of (frame vv vr vp rr rp uu pp)).det =
      uu * (vv*rr*pp + 2*vr*rp*vp - vv*rp^2 - rr*vp^2 - pp*vr^2) := by
  let e : Idx ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_reindex_self e, Matrix.det_succ_row_zero]
  have e₀ : e.symm 0 = V₀ := by decide
  have e₁ : e.symm 1 = U₁ := by decide
  have e₂ : e.symm 2 = Z₂ := by decide
  have e₃ : e.symm 3 = P₃ := by decide
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, frame, e₀, e₁, e₂, e₃, Fin.succAbove]
  ring

private theorem det_aux {d a S B L Y U V : ℝ} (hd : d ≠ 0) (hs : S ≠ 0)
    (hy : Y ≠ 0) (he : B = S + a^2*Y) :
    (Matrix.of (coefficients d a S B L Y U V)).det =
      -((B-U*V*L)/d)^2*S^2 := by
  rw [he]
  unfold coefficients
  rw [det_frame]
  field_simp
  ring

/-- The Jacobian factor (h²+a²)/(h−M) stays nonzero even at the
bifurcation surface, where the advanced coordinate v is undefined. -/
theorem determinant (H : Simple M a Q h) (hx : valid a h x) :
    (Matrix.of (bridge M a h x)).det =
      -((h^2+a^2)/(h-M))^2 * scale a h x ^ 2 := by
  unfold bridge
  rw [det_aux H.slope hx.1 hx.2 (by unfold scale sigma; ring)]
  unfold radius offset
  ring

/-- The extended tensor has no degeneracy at either branch of the horizon. -/
theorem nonsingular (H : Simple M a Q h) (hx : valid a h x) :
    (Matrix.of (bridge M a h x)).det < 0 := by
  rw [determinant H hx]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos
    (sq_pos_of_ne_zero (div_ne_zero H.radius H.slope))) (sq_pos_of_ne_zero hx.1)

private theorem coord_analytic (i : Idx) (x : SpaceTime 3) :
    AnalyticAt ℝ (fun z : SpaceTime 3 => z i) x :=
  (Lorentz.Vector.coordCLM i).analyticAt x

/-- Analyticity includes U = V = 0. The field is specified by a
potential so its exterior derivative also extends there. -/
theorem analytic (H : Simple M a Q h) (hx : valid a h x) (i j : Idx) :
    AnalyticAt ℝ (fun z => bridge M a h z i j) x ∧
    AnalyticAt ℝ (fun z => gaugeField M a Q h z i) x := by
  have hu := coord_analytic U₁ x
  have hv := coord_analytic V₀ x
  have hk := coord_analytic Z₂ x
  have hr : AnalyticAt ℝ (radius h) x := analyticAt_const.add (hu.mul hv)
  have hs : AnalyticAt ℝ (scale a h) x :=
    (hr.pow 2).add (analyticAt_const.mul (hk.pow 2))
  constructor
  · unfold bridge coefficients frame
    split_ifs <;> fun_prop (disch := first | exact hx.1 | exact hx.2 | exact H.slope)
  · simp only [gaugeField]
    split_ifs <;> fun_prop (disch := first | exact hx.1 | exact mul_ne_zero H.slope hx.1)

end PhyslibElectromagnetism.Curved.Kruskal
