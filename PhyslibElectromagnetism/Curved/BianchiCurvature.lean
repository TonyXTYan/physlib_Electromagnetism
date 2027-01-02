/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.BianchiChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Einstein equations for a magnetised Bianchi I universe

Compute the Ricci contraction using only the chart, the two kinematic
equations and an arbitrary instantaneous derivative of the state. Compare
the resulting Einstein tensor with the sum of the perfect-fluid and
Maxwell stresses. No constraint or evolution laws enter either calculation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

open SpaceTime GeneralRelativity
open scoped SpaceTime

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Y₂" => (Sum.inr 1 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

variable {f : ℝ → State} {x v : State} {z : SpaceTime 3} {t γ : ℝ}

/-- Covariant Ricci components as functions of the state and its time derivative. -/
def ricci (x v : State) := diagonal
  (-(2*(v 2 + x 2^2) + v 3 + x 3^2))
  ((v 2 + theta x*x 2) * x 0^2)
  ((v 3 + theta x*x 3) * x 1^2)

/-- Scalar curvature in proper time. -/
def scalar (x v : State) :=
  2 * (2*v 2 + v 3 + 3*x 2^2 + 2*x 2*x 3 + x 3^2)

/-- Einstein tensor in the coordinate basis, prior to imposing any
field equations. The first entry depends only on the initial state. -/
def einstein (x v : State) := diagonal
  (x 2^2 + 2*x 2*x 3)
  (-(v 2 + v 3 + x 2^2 + x 2*x 3 + x 3^2) * x 0^2)
  (-(2*v 2 + 3*x 2^2) * x 1^2)

set_option maxHeartbeats 2500000 in
private theorem contract (x v : State) (i j : Idx) :
    (∑ k, (gammaRate x v k j i * (if k = T₀ then 1 else 0) -
      gammaRate x v k k i * (if j = T₀ then 1 else 0) +
      ∑ l, (gamma x k k l * gamma x l j i - gamma x k j l * gamma x l k i))) =
      ricci x v i j := by
  simp only [four]
  fin_cases i <;> fin_cases j <;>
    simp [gammaRate, gamma, table, diagonal, ricci, theta] <;> ring

/-- Ricci follows from the full Riemann tensor of the chart. -/
theorem ricci_eq (hp : Physical (f (z T₀))) (h : ∀ᶠ s in 𝓝 (z T₀), Kinematic f s)
    (dv : HasDerivAt f v (z T₀)) (i j : Idx) :
    (chart f).ricciComp z i j = ricci (f (z T₀)) v i j := by
  simp only [CoordinateMetric.ricciComp, CoordinateMetric.riemannComp,
    christoffel_rate hp h dv, christoffel hp h.self_of_nhds]
  exact contract _ _ i j

/-- Trace the Ricci tensor with the inverse metric. -/
theorem scalar_eq (hp : Physical (f (z T₀))) (h : ∀ᶠ s in 𝓝 (z T₀), Kinematic f s)
    (dv : HasDerivAt f v (z T₀)) :
    (chart f).ricciScalar z = scalar (f (z T₀)) v := by
  have hA := hp.1.ne'
  have hD := hp.2.1.ne'
  simp only [CoordinateMetric.ricciScalar, chart_gi, ricci_eq hp h dv, four]
  simp [inverse, ricci, scalar, theta, diagonal]
  field_simp
  ring

/-- All sixteen components of the Einstein tensor from the metric. -/
theorem einstein_eq (hp : Physical (f (z T₀))) (h : ∀ᶠ s in 𝓝 (z T₀), Kinematic f s)
    (dv : HasDerivAt f v (z T₀)) (i j : Idx) :
    (chart f).einsteinComp z i j = einstein (f (z T₀)) v i j := by
  rw [CoordinateMetric.einsteinComp, ricci_eq hp h dv, scalar_eq hp h dv, chart_g]
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, einstein, metric, scalar, theta, ricci] <;> ring

/-- Unit-strength axial magnetic two-form in the coordinate basis. -/
def axial (i j : Idx) : ℝ :=
  if i = X₁ ∧ j = Y₂ then 1 else if i = Y₂ ∧ j = X₁ then -1 else 0

/-- Maxwell field with comoving magnetic induction B. -/
def magnetic (x : State) (i j : Idx) := (x 0^2 * x 6) * axial i j

/-- The comoving observer sees no electric field. -/
theorem ideal (x : State) : Plasma.force (magnetic x) Fluid.rest = 0 := by
  funext i
  simp only [Plasma.force, four]
  fin_cases i <;> simp [magnetic, axial, Fluid.rest, Slice.time]

/-- The Maxwell invariant is 2B². -/
theorem magnetic_square (hp : Physical x) : Curved.invariant (inverse x) (magnetic x) = 2*x 6^2 := by
  have hA := hp.1.ne'
  simp only [Curved.invariant, raise, four]
  simp [inverse, diagonal, magnetic, axial]
  field_simp
  ring

/-- The source is the sum of covariant perfect-fluid and Maxwell stresses. -/
def total (γ : ℝ) (x : State) (i j : Idx) :=
  Fluid.perfect (metric x) (-Fluid.rest) (energy x) (pressure γ x) i j +
  stress (metric x) (inverse x) (magnetic x) i j

/-- Equal electromagnetic energy density and transverse pressure, with
the opposite longitudinal contribution, follow from the two-form. -/
theorem total_eq (hp : Physical x) (γ : ℝ) (i j : Idx) :
    8 * Real.pi * total γ x i j =
      diagonal (8*Real.pi * energy x + x 6^2)
        ((8*Real.pi * pressure γ x + x 6^2) * x 0^2)
        ((8*Real.pi * pressure γ x - x 6^2) * x 1^2) i j := by
  have hA := hp.1.ne'
  have hpi := Real.pi_pos
  simp only [total, Fluid.perfect, stress, magnetic_square hp, four]
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverse, diagonal, magnetic, axial, Fluid.rest, Slice.time] <;>
    field_simp <;> ring

/-- The Einstein equations are equivalent to one constraint and the
two evolution equations for the logarithmic expansion rates. -/
theorem einstein_iff (hp : Physical (f (z T₀))) (h : ∀ᶠ s in 𝓝 (z T₀), Kinematic f s)
    (dv : HasDerivAt f v (z T₀)) (γ : ℝ) :
    (∀ i j, (chart f).einsteinComp z i j = 8 * Real.pi * total γ (f (z T₀)) i j) ↔
      constraint (f (z T₀)) = 0 ∧ v 2 = dh γ (f (z T₀)) ∧ v 3 = dk γ (f (z T₀)) := by
  simp only [einstein_eq hp h dv, total_eq hp]
  generalize f (z T₀) = y at hp ⊢
  constructor
  · intro eq
    have ut := eq T₀ T₀
    have ux := eq X₁ X₁
    have uz := eq Z₃ Z₃
    simp [einstein, diagonal, hp.1.ne', hp.2.1.ne'] at ut ux uz
    unfold constraint dk dh
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hc, hv, hw⟩ i j
    have e : y 2 ^ 2 + 2*y 2*y 3 = 8*Real.pi * energy y + y 6^2 := by
      unfold constraint at hc
      linarith
    simp only [einstein, hv, hw, e]
    fin_cases i <;> fin_cases j <;> simp [diagonal, dk, dh, hp.1.ne', hp.2.1.ne'] <;> ring

end PhyslibElectromagnetism.Curved.Bianchi
