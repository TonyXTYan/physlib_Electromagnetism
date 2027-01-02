/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Reciprocal inductive circuits

Fixed linear coils in the quasistatic regime. Currents enter the marked
terminals. L, K and signed M are in henries, resistances in ohms,
externally applied flux linkages in Wb turns, time in seconds.
-/
@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Induction

/-- With Faraday's sign, the emf due to external linkage and the
neighbour's current is minus the derivative of their combined linkage.
Constant currents and a linear flux ramp are admissible. -/
theorem emf (Φ i : ℝ → ℝ) (t M f j : ℝ) (h : HasDerivAt Φ f t)
    (hi : HasDerivAt i j t) :
    HasDerivAt (fun s => -(Φ s + M*i s)) (-(f + M*j)) t :=
  (h.add (hi.const_mul M)).neg

/-- Magnetic energy in joules of a reciprocal pair. -/
def energy (L K M x y : ℝ) := (L*x^2+K*y^2)/2 + M*x*y

/-- Strictly subcritical mutual coupling gives positive stored energy
at every nonzero current pair, for example L = K = 2 and M = ±1. -/
theorem positive (L K M x y : ℝ) (hl : 0 < L) (hm : M^2 < L*K)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < energy L K M x y := by
  have h : 2*L*energy L K M x y = (L*x+M*y)^2 + (L*K-M^2)*y^2 := by
    unfold energy
    ring
  apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 2*L)
  rw [h]
  by_cases hy : y = 0
  · have hx := hne.resolve_right (not_not.mpr hy)
    simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero hl.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hm) (sq_pos_of_ne_zero hy))

/-- Integrate the two loop equations using midpoint currents. U,V are
applied volt-seconds minus the change in external linkage. The identity
splits input work into stored energy change and Joule heat. With zero
drive and nonnegative resistances and step, energy cannot increase. -/
theorem midpoint (L K M R S dt U V x y X Y : ℝ)
    (h₁ : L*(X-x)+M*(Y-y)+dt*R*((X+x)/2) = U)
    (h₂ : M*(X-x)+K*(Y-y)+dt*S*((Y+y)/2) = V) :
    energy L K M X Y - energy L K M x y +
      dt*(R*((X+x)/2)^2+S*((Y+y)/2)^2) = U*((X+x)/2)+V*((Y+y)/2) := by
  rw [← h₁, ← h₂]
  unfold energy
  ring

end PhyslibElectromagnetism.Induction
