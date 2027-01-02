/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MagneticShock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A family of compressive magnetised shocks

Use the gamma-law equation of state with γ = 2. Vary b/n = k, assigning
the rest of the fixed total pressure to thermal pressure. The family
exists for k²/(8π) < 15/32 and includes genuinely magnetised states.
The tangential magnetic field grows across the shock while the
tangential electric field is continuous.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Shock

/-- Magnetic pressure divided by n² when b/n = k. -/
def magneticRatio (k : ℝ) := k^2/(8*Real.pi)

variable {k : ℝ} (h : magneticRatio k < 15/32)

/-- Positivity of the thermal part after subtracting magnetic pressure. -/
theorem thermal_pos (h : magneticRatio k < 15/32) (n C : ℝ) (hn : 0 < n) (hc : 15/32 ≤ C) :
    0 < n^2 * (C - magneticRatio k) :=
  mul_pos (sq_pos_of_pos hn) (sub_pos.mpr (lt_of_lt_of_le h hc))

/-- Upstream flow with v = 15/17 and unit baryon flux. -/
def upstream (h : magneticRatio k < 15/32) : State :=
  let p := (8/15 : ℝ)^2 * (15/32 - magneticRatio k)
  ⟨8/15, 8/15+p, p, 8/15*k, 17/8, 15/8, by norm_num,
    thermal_pos h _ _ (by norm_num) le_rfl, by norm_num, by norm_num⟩

/-- Downstream flow with v = 3/5 and the same unit baryon flux. -/
def downstream (h : magneticRatio k < 15/32) : State :=
  let p := (4/3 : ℝ)^2 * (93/160 - magneticRatio k)
  ⟨4/3, 4/3+p, p, 4/3*k, 5/4, 3/4, by norm_num,
    thermal_pos h _ _ (by norm_num) (by norm_num), by norm_num, by norm_num⟩

/-- Both states obey p = (γ−1)(e−n) with γ = 2. -/
theorem gamma_law :
    (upstream h).p = (upstream h).e - (upstream h).n ∧
    (downstream h).p = (downstream h).e - (downstream h).n := by
  simp [upstream, downstream]

/-- Every member of the family solves all the weak conservation equations. -/
theorem shock_solution : balances (upstream h) (downstream h) := by
  rw [balances_iff]
  unfold State.mass State.enthalpy State.pressure
  norm_num [upstream, downstream, magneticRatio]
  repeat' first | constructor | ring1

private theorem log_ratio (S : State) :
    S.specific 2 = Real.log (S.p / S.n^2) := by
  rw [Real.log_div S.pressure_pos.ne' (pow_ne_zero 2 S.density_pos.ne'), Real.log_pow]
  simp [State.specific, Magnetofluid.entropy]

/-- The downstream entropy strictly exceeds the upstream entropy.
Reversing the jump therefore violates the weak entropy condition. -/
theorem entropy_increase : (upstream h).specific 2 < (downstream h).specific 2 := by
  rw [log_ratio, log_ratio]
  apply Real.log_lt_log (div_pos (upstream h).pressure_pos (sq_pos_of_pos (upstream h).density_pos))
  norm_num [upstream, downstream]

/-- Entropy selects one orientation although both jumps conserve all
three families of currents. -/
theorem admissible :
    production 0 ((upstream h).entropyCurrent 2) ((downstream h).entropyCurrent 2) ∧
    balances (downstream h) (upstream h) ∧
    ¬ production 0 ((downstream h).entropyCurrent 2) ((upstream h).entropyCurrent 2) := by
  have hr : balances (downstream h) (upstream h) := by
    obtain ⟨hm, hi, he, hp⟩ := (balances_iff _ _).mp (shock_solution h)
    exact (balances_iff _ _).mpr ⟨hm.symm, hi.symm, he.symm, hp.symm⟩
  rw [entropy_iff (shock_solution h) (by norm_num [State.mass, upstream]),
    entropy_iff hr (by norm_num [State.mass, downstream])]
  exact ⟨(entropy_increase h).le, hr, (entropy_increase h).not_ge⟩

/-- A nonzero field is permitted. In particular k = √π/2 gives
magnetic pressure divided by n² equal to 1/32. -/
theorem magnetised :
    ∃ k : ℝ, k ≠ 0 ∧ magneticRatio k < 15/32 := by
  refine ⟨Real.sqrt Real.pi / 2, by positivity, ?_⟩
  have hp := Real.pi_pos
  unfold magneticRatio
  rw [div_pow, Real.sq_sqrt hp.le]
  field_simp
  norm_num

end PhyslibElectromagnetism.Curved.Shock
