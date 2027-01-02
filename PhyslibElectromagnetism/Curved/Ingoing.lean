/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ChartJet
public import PhyslibElectromagnetism.Curved.RotatingStress
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A chart through the Kerr–Newman horizons

Use advanced coordinates (v,r,u,ψ), u = cos θ. Relative to GRKit's
Kerr–Schild radial shift, v is the Kerr–Schild time plus r. The azimuth
has the same shift as in grkit-metric/src/kerr_schild.rs. There is no
factor of Δ in any denominator. Coordinates have orientation (v,r,u,ψ)
and use the same signature (−,+,+,+) and units G = c = 1 as Rotating.
The physical angular strip is −1 < u < 1.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Ingoing
open SpaceTime GeneralRelativity Rotating
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}

/-- Regularity is independent of mass and charge. Exclude Σ = 0
and the coordinate axes. In particular, Δ is allowed to vanish. -/
def regular (a : ℝ) (x : SpaceTime 3) : Prop :=
  weight a x ≠ 0 ∧ 1 - x U₂ ^ 2 ≠ 0

/-- On this domain a reference radial polynomial with zero mass has no
zero. This lets us reuse chart derivatives and the mass-independent
Maxwell density even where the physical horizon polynomial vanishes. -/
theorem reference (hx : regular a x) (Q : ℝ) : Rotating.regular 0 a Q x := by
  refine ⟨hx.1, ?_, hx.2⟩
  have h : x R₁ ≠ 0 ∨ a ≠ 0 := by
    by_contra! he
    exact hx.1 (by simp [weight, sigma, he.1, he.2])
  simp only [delta, mul_zero, zero_mul, sub_zero]
  rcases h with hr | ha <;> positivity

/-- Both coordinate denominators remain nonzero in a neighbourhood. -/
theorem nearby (hx : regular a x) : ∀ᶠ z in 𝓝 x, regular a z := by
  have hs := (Jet.S : Jet 0 a 1).diff (reference hx 1)
  have hy := (Jet.Y : Jet 0 a 1).diff (reference hx 1)
  have e : (Jet.S : Jet 0 a 1).val = weight a := by funext z; simp
  have f : (Jet.Y : Jet 0 a 1).val = fun z => 1 - z U₂ ^ 2 := by funext z; simp
  rw [e] at hs
  rw [f] at hy
  exact (hs.continuousAt.eventually_ne hx.1).and (hy.continuousAt.eventually_ne hx.2)

/-- Sum over the four chart directions. -/
theorem sum4 (f : Idx → ℝ) : ∑ i, f i = f V₀ + (f R₁ + f U₂ + f P₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

/-- Split the equatorial radius factor into Σ and the angular term. -/
theorem radius_identity (a : ℝ) (x : SpaceTime 3) :
    x R₁ ^ 2 + a^2 = weight a x + a^2 * (1 - x U₂ ^ 2) := by
  unfold weight sigma
  ring

/-- Symmetric components in the v,r,ψ block with a separate polar component. -/
def frame {α : Type} [Zero α] (vv vr vp rr rp uu pp : α) (i j : Idx) : α :=
  if i = V₀ then if j = V₀ then vv else if j = R₁ then vr else if j = P₃ then vp else 0
  else if i = R₁ then if j = V₀ then vr else if j = R₁ then rr else if j = P₃ then rp else 0
  else if i = P₃ then if j = V₀ then vp else if j = R₁ then rp else if j = P₃ then pp else 0
  else if j = U₂ then uu else 0

private theorem frame_symm (vv vr vp rr rp uu pp : ℝ) (i j : Idx) :
    frame vv vr vp rr rp uu pp i j = frame vv vr vp rr rp uu pp j i := by
  fin_cases i <;> fin_cases j <;> simp [frame]

/-- The regular ingoing metric. The radial coordinate vector is null. -/
def metric (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame ((a^2*Y-D)/S) 1 (-a*Y*(B-D)/S) 0 (-a*Y) (S/Y) (Y*(B^2-a^2*D*Y)/S)

/-- The inverse in advanced coordinates has gʳʳ = Δ/Σ. -/
def inverse (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame (a^2*Y/S) (B/S) (a/S) (D/S) (a/S) (Y/S) (1/(S*Y))

/-- Explicit source array to compare with the independent Ricci calculation. -/
def source (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  frame (Q^2*(D+a^2*Y)/S^3) (-Q^2/S^2) (-Q^2*a*Y*(D+B)/S^3) 0 (Q^2*a*Y/S^2)
    (Q^2/(S*Y)) (Q^2*Y*(B^2+a^2*D*Y)/S^3)

/-- Both metric arrays are symmetric, including on a horizon. -/
theorem symmetry (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    metric M a Q x i j = metric M a Q x j i ∧ inverse M a Q x i j = inverse M a Q x j i :=
  ⟨frame_symm _ _ _ _ _ _ _ i j, frame_symm _ _ _ _ _ _ _ i j⟩

set_option maxHeartbeats 1200000 in
/-- The mixed-index identity holds without dividing by Δ. -/
theorem product (M Q : ℝ) (hx : regular a x) (i j : Idx) :
    (∑ k, metric M a Q x i k * inverse M a Q x k j) = if i = j then 1 else 0 := by
  obtain ⟨hs, hy⟩ := hx
  rw [sum4]
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverse, frame, radius_identity] <;> field_simp <;> ring

/-- Physlib coordinate metric including the zero set of Δ. -/
def chart (M a Q : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (metric M a Q) (inverse M a Q) {z | regular a z}
    (fun z i j => (symmetry M a Q z i j).1) (fun _ hz => product M Q hz)

/-- Covariant components of the advanced chart. -/
@[simp] theorem chart_g (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    (chart M a Q).gComp x i j = metric M a Q x i j := by simp [chart]

/-- Inverse components of the advanced chart. -/
@[simp] theorem chart_gi (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    (chart M a Q).ginvComp x i j = inverse M a Q x i j := by simp [chart]

private theorem det_frame (vv vr vp rr rp uu pp : ℝ) :
    (Matrix.of (frame vv vr vp rr rp uu pp)).det =
      uu * (vv*rr*pp + 2*vr*rp*vp - vv*rp^2 - rr*vp^2 - pp*vr^2) := by
  let e : Idx ≃ Fin 4 := finSumFinEquiv
  rw [← Matrix.det_reindex_self e, Matrix.det_succ_row_zero]
  have e₀ : e.symm 0 = V₀ := by decide
  have e₁ : e.symm 1 = R₁ := by decide
  have e₂ : e.symm 2 = U₂ := by decide
  have e₃ : e.symm 3 = P₃ := by decide
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, frame, e₀, e₁, e₂, e₃, Fin.succAbove]
  ring

/-- The determinant fixes the same volume factor Σ on and off the horizons. -/
theorem determinant (M Q : ℝ) (hx : regular a x) :
    (Matrix.of (inverse M a Q x)).det = -1 / weight a x ^ 2 := by
  obtain ⟨hs, hy⟩ := hx
  unfold inverse
  rw [det_frame, radius_identity a x]
  field_simp
  ring

end PhyslibElectromagnetism.Curved.Ingoing
