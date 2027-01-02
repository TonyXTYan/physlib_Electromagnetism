/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.ShockFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Smooth transverse relativistic magnetofluids

Use c = 1, unit baryon rest mass, Gaussian charge and signature
(−,+,+,+). Take a gamma-law gas with γ = 2, positive constant thermal
coefficient K = p/n² and constant signed comoving magnetic field per
baryon k = b/n. The fluid moves along x and its field points along z.
Write C = K + k²/(8π), sinh² q = 2 C n and use rapidity y. This
parametrises the same ideal states and stress as the planar shock
calculation, here allowing the state to vary in time and space.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "X₁" => (Sum.inr 0 : Idx)
local notation "Y₂" => (Sum.inr 1 : Idx)
local notation "Z₃" => (Sum.inr 2 : Idx)

/-- Isentropic gas constant K and signed magnetic flux per baryon k. -/
structure Law where
  K : ℝ
  k : ℝ
  positive : 0 < K

/-- Density scale 1/(2 C), incorporating thermal and magnetic pressure. -/
def scale (L : Law) := (2 * (L.K + magneticRatio L.k))⁻¹

/-- The density scale is positive for every real magnetic strength. -/
theorem scale_pos (L : Law) : 0 < scale L := by
  have ht := L.positive
  unfold scale magneticRatio
  positivity

/-- Proper baryon density. -/
def density (L : Law) (q : ℝ) := scale L * sinh q ^ 2

/-- Ideal perpendicular state with positive pressure and future unit
velocity, parameterised by y and positive q. -/
def state (L : Law) (y q : ℝ) (hq : 0 < q) : State :=
  let n := density L q
  let p := L.K * n ^ 2
  have hn : 0 < n := mul_pos (scale_pos _) (sq_pos_of_pos (sinh_pos_iff.mpr hq))
  ⟨n, n+p, p, L.k*n, cosh y, sinh y, hn, mul_pos L.positive (sq_pos_of_pos hn),
    cosh_pos _, cosh_sq' _⟩

variable (L : Law) (y q : ℝ) (hq : 0 < q)

/-- The combined pressure is C n², or n sinh² q / 2. -/
theorem pressure_eq : (state L y q hq).pressure = density L q * sinh q ^ 2 / 2 := by
  have hp : 0 < L.K + magneticRatio L.k := by
    have ht := L.positive
    unfold magneticRatio
    positivity
  change L.K * density L q ^ 2 + (L.k * density L q)^2 / (8 * π) = _
  rw [show (L.k * density L q)^2 / (8 * π) = magneticRatio L.k * density L q ^ 2 by
    unfold magneticRatio; ring, ← add_mul]
  unfold density scale
  field_simp

/-- The enthalpy per baryon equals cosh² q including magnetic inertia. -/
theorem enthalpy_eq : (state L y q hq).enthalpy = cosh q ^ 2 := by
  have hn := (state L y q hq).density_pos
  have hp := pressure_eq L y q hq
  let S := state L y q hq
  change S.pressure = S.n * sinh q ^ 2 / 2 at hp
  have he : S.e = S.n + S.p := rfl
  unfold State.pressure at hp
  change (S.e + S.p + S.b ^ 2 / (4 * π)) / S.n = _
  rw [div_eq_iff hn.ne', he, cosh_sq']
  rw [show S.b ^ 2 / (4 * π) = 2 * (S.b ^ 2 / (8 * π)) by ring]
  linarith

private theorem four (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f X₁ + f Y₂ + f Z₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

/-- Time row of the mixed total stress, complementing the spatial flux
already used in the weak planar shock equations. -/
theorem stress_density (S : State) (j : Idx) :
    (S.stressCurrent j).density =
      if j = T₀ then -(S.n*S.enthalpy*S.w^2 - S.pressure)
      else if j = X₁ then S.n*S.enthalpy*S.w*S.u else 0 := by
  have hn := S.density_pos.ne'
  have hp := Real.pi_ne_zero
  simp only [State.stressCurrent, State.total, Fluid.perfect, stress, S.square, four]
  fin_cases j <;> simp [Fluid.eta, Slice.time, State.twoForm, State.covelocity,
    State.enthalpy, State.pressure] <;> field_simp <;> ring_nf
  rw [S.unit]
  ring

/-- Energy density, mixed flux and longitudinal pressure in the lab frame. -/
def energy (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * cosh y ^ 2 - density L q * sinh q ^ 2 / 2

/-- Momentum density equals energy flux. -/
def momentum (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * cosh y * sinh y

/-- Normal stress for a magnetic field transverse to the motion. -/
def normal (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * sinh y ^ 2 + density L q * sinh q ^ 2 / 2

/-- Current identity for every lower index of the total stress. -/
theorem stress_eq (j : Idx) :
    (state L y q hq).stressCurrent j =
      if j = T₀ then ⟨-energy L y q, -momentum L y q⟩
      else if j = X₁ then ⟨momentum L y q, normal L y q⟩ else ⟨0, 0⟩ := by
  have hf := (state L y q hq).stress_flux j
  rw [Current.normal, zero_mul, sub_zero, enthalpy_eq, pressure_eq] at hf
  conv_lhs => rw [← show Current.mk ((state L y q hq).stressCurrent j).density
      ((state L y q hq).stressCurrent j).flux = (state L y q hq).stressCurrent j from rfl]
  rw [stress_density, hf, enthalpy_eq, pressure_eq]
  simp only [State.mass, state, energy, momentum, normal]
  split_ifs <;> congr 1 <;> ring


end PhyslibElectromagnetism.Curved.Fast
