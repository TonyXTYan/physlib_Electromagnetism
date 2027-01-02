/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.Ingoing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Overlap and null generators of the advanced Kerr–Newman chart

Pull back the metric, A and dA along the advanced coframe on the
Boyer–Lindquist domain. Only A acquires a radial term. The vector
∂ᵥ + Ω ∂ψ is normal and null on each regular root of Δ. Both Ω and
the electric potential of the generator are independent of latitude.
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


/-- Jacobian of dv = dt + (r²+a²)dr/Δ, dψ = dφ + a dr/Δ.
Only r and u enter the metric and potential, and neither changes. -/
def coframe (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  if i = j then 1 else if j = R₁ then
    if i = V₀ then (x R₁ ^ 2 + a^2) / delta M a Q (x R₁)
    else if i = P₃ then a / delta M a Q (x R₁) else 0
  else 0

/-- Pull back a covariant pair of indices by the coordinate Jacobian. -/
def pull (J T : Tensor) (i j : Idx) : ℝ :=
  ∑ k, ∑ l, J k i * J l j * T k l

set_option maxHeartbeats 2000000 in
/-- The advanced metric pulls back to the Boyer–Lindquist metric wherever
both charts are regular. -/
theorem overlap_metric (hx : Rotating.regular M a Q x) :
    pull (coframe M a Q x) (metric M a Q x) = Rotating.metric M a Q x := by
  obtain ⟨hs, hd, hy⟩ := hx
  funext i j
  simp only [pull, sum4]
  simp [coframe]
  fin_cases i <;> fin_cases j <;>
    simp [metric, frame, Rotating.metric, block, radius_identity] <;> field_simp <;> ring

/-- Pullback of the advanced potential differs by −Qr dr/Δ. -/
theorem overlap_potential (hx : Rotating.regular M a Q x) (j : Idx) :
    (∑ i, coframe M a Q x i j * potential a Q x i) =
      potential a Q x j - if j = R₁ then Q*x R₁ / delta M a Q (x R₁) else 0 := by
  obtain ⟨hs, hd, hy⟩ := hx
  unfold weight at hs
  rw [sum4]
  fin_cases j <;> simp [coframe, potential, phiPart, timePart]
  field_simp
  unfold sigma
  ring

/-- The two-form itself agrees on the overlap, including radial entries. -/
theorem overlap_field (hx : Rotating.regular M a Q x) :
    pull (coframe M a Q x) (field (potential a Q) x) = field (potential a Q) x := by
  rw [field_eq Q hx.1]
  funext i j
  simp only [pull, sum4]
  simp [coframe, Rotating.mixed, entries]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The angular velocity of the normalised generator at radius r. -/
def omega (a r : ℝ) := a / (r^2 + a^2)

/-- Components of ∂ᵥ + Ω ∂ψ, extended at fixed Ω. -/
def generator (Ω : ℝ) (i : Idx) : ℝ :=
  if i = V₀ then 1 else if i = P₃ then Ω else 0

/-- The denominator of Ω is positive on the advanced chart. -/
theorem radius_pos (hx : regular a x) : 0 < x R₁ ^ 2 + a^2 := by
  exact lt_of_le_of_ne (show 0 ≤ x R₁ ^ 2 + a^2 by positivity)
    (Ne.symm (by simpa [delta] using (reference hx 0).2.1))

/-- On Δ = 0 the generator lowers to (Σ/(r²+a²)) dr. -/
theorem normal (hx : regular a x) (hd : delta M a Q (x R₁) = 0) (i : Idx) :
    (∑ j, metric M a Q x i j * generator (omega a (x R₁)) j) =
      if i = R₁ then weight a x / (x R₁ ^ 2 + a^2) else 0 := by
  have hb := (radius_pos hx).ne'
  have hs := hx.1
  rw [sum4]
  fin_cases i <;> simp [generator, omega, metric, frame, hd] <;> field_simp <;>
    (try simp only [radius_identity]) <;> ring

/-- The generator has zero squared norm on both regular horizons. -/
theorem null (hx : regular a x) (hd : delta M a Q (x R₁) = 0) :
    let χ := generator (omega a (x R₁))
    (∑ i, χ i * ∑ j, metric M a Q x i j * χ j) = 0 := by
  simp only [normal hx hd]
  simp [generator]

/-- Horizon electrostatic potential −A(χ) is Qr/(r²+a²). -/
theorem electric_potential (Q : ℝ) (hx : regular a x) :
    -(∑ i, potential a Q x i * generator (omega a (x R₁)) i) =
      Q*x R₁ / (x R₁ ^ 2 + a^2) := by
  have hb := (radius_pos hx).ne'
  have hs := hx.1
  unfold weight at hs
  rw [sum4]
  simp [generator, omega, potential, timePart, phiPart]
  field_simp
  unfold sigma
  ring

end PhyslibElectromagnetism.Curved.Ingoing
