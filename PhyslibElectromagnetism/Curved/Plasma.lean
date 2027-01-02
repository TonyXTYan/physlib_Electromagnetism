/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Evolution
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FieldSimp

/-!
# Force-free fields and ideal induction

Use the conventions of `Curved.Slice`. In an oriented coordinate chart the
contraction Fₐᵦ uᵇ gives the Lorentz force density for u = J. For u a
fluid four-velocity its vanishing says the electric field measured by the
fluid is zero. This is the ideal conductivity condition, distinct from
vanishing force on the current. Neither assumes a model for the fluid
pressure or density.

The split contraction and induction equation use the coordinate alternating
symbol. Lengths and subluminal speeds in the drift results refer specifically
to an oriented local orthonormal frame with c = 1. For example, perpendicular
unit electric and twice-unit magnetic fields give drift speed 1/2.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Plasma
open Matrix Slice Filter Topology
open SpaceTime hiding space time

local notation "Vec" => Fin 3 → ℝ

/-- Spatial components of a four-vector. -/
def spatial (u : Form) : Vec := fun i => u (space i)

/-- Electric components of a two-form. -/
def e (F : Tensor) : Vec := fun i => F (space i) time

/-- Magnetic flux components of a two-form. -/
def b (F : Tensor) : Vec := fun i => F (space (i+1)) (space (i+2))

/-- Lorentz force covector for a contravariant current u. -/
def force (F : Tensor) (u : Form) (i : Idx) : ℝ := ∑ j, F i j * u j

variable {F : Tensor} {u : Form}

/-- The time component is minus the power delivered to the charges. -/
theorem power (hs : ∀ i j, F i j = -F j i) :
    force F u time = -(e F ⬝ᵥ spatial u) := by
  have h : F time time = 0 := by linarith only [hs time time]
  rw [force, Fintype.sum_sum_type, Fin.sum_univ_one]
  change F time time * u time + _ = _
  rw [h, zero_mul, zero_add, dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hs time, neg_mul]; rfl

/-- The three spatial components give the charge and magnetic forces. -/
theorem spatial_force (hs : ∀ i j, F i j = -F j i) :
    spatial (force F u) = u time • e F + spatial u ⨯₃ b F := by
  have h (i : Idx) : F i i = 0 := by linarith only [hs i i]
  ext i
  fin_cases i <;> simp [spatial, force, Fintype.sum_sum_type,
    Fin.sum_univ_three, cross_apply, b, e, space, time, h]
  · rw [hs (Sum.inr 0) (Sum.inr 2)]
    ring
  · rw [hs (Sum.inr 1) (Sum.inr 0)]
    ring
  · rw [hs (Sum.inr 2) (Sum.inr 1)]
    ring

/-- Exact split of the force-free condition Fₐᵦ Jᵇ = 0. -/
theorem force_free_iff (hs : ∀ i j, F i j = -F j i) :
    force F u = 0 ↔ e F ⬝ᵥ spatial u = 0 ∧ u time • e F + spatial u ⨯₃ b F = 0 := by
  rw [← spatial_force hs]
  constructor
  · intro hf
    have hp := power (u := u) hs
    rw [hf, Pi.zero_apply, eq_comm, neg_eq_zero] at hp
    exact ⟨hp, by rw [hf]; rfl⟩
  · rintro ⟨hp, hv⟩
    funext i
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change force F u time = 0
      rw [power hs, hp, neg_zero]
    · exact congrFun hv i

/-- A force-free current with nonzero charge density forces E · B = 0.
A neutral or zero current alone does not imply this degeneracy. -/
theorem degenerate (hs : ∀ i j, F i j = -F j i) (hf : force F u = 0)
    (hρ : u time ≠ 0) : e F ⬝ᵥ b F = 0 := by
  have h := congrArg (fun v => b F ⬝ᵥ v) ((force_free_iff hs).mp hf).2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dot_cross_self,
    add_zero, dotProduct_zero] at h
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp h).resolve_left hρ

/-- Coordinate three-velocity, assuming a nonzero temporal component. -/
def velocity (u : Form) : Vec := (u time)⁻¹ • spatial u

/-- Ideal conductivity implies E = −v × B in coordinate variables. -/
theorem ideal_electric (hs : ∀ i j, F i j = -F j i) (hi : force F u = 0)
    (ht : u time ≠ 0) : e F = -(velocity u ⨯₃ b F) := by
  have h := eq_neg_of_add_eq_zero_left ((force_free_iff hs).mp hi).2
  rw [velocity, map_smul, LinearMap.smul_apply, ← smul_neg, ← h, inv_smul_smul₀ ht]

/-- Perpendicular drift in an orthonormal frame. -/
def drift (E B : Vec) : Vec := (B ⬝ᵥ B)⁻¹ • (E ⨯₃ B)

/-- Force balance fixes the entire current perpendicular to a nonzero
magnetic field. The parallel current is retained explicitly. -/
theorem current_split (hs : ∀ i j, F i j = -F j i) (hf : force F u = 0)
    (hb : b F ⬝ᵥ b F ≠ 0) :
    spatial u = u time • drift (e F) (b F) +
      ((spatial u ⬝ᵥ b F) / (b F ⬝ᵥ b F)) • b F := by
  have h := eq_neg_of_add_eq_zero_right ((force_free_iff hs).mp hf).2
  have he := cross_cross_eq_smul_sub_smul (spatial u) (b F) (b F)
  rw [h, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at he
  ext i
  have hi := congrFun he i
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
  simp only [drift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith only [hi]

/-- An ideal transport velocity exists for magnetically dominated,
degenerate fields. Its squared speed is E²/B² in an orthonormal frame.
Adding a field-parallel velocity would leave the induction equation unchanged. -/
theorem drift_ideal (E B : Vec) (he : E ⬝ᵥ B = 0) (hm : E ⬝ᵥ E < B ⬝ᵥ B) :
    E + drift E B ⨯₃ B = 0 ∧ drift E B ⬝ᵥ drift E B = (E ⬝ᵥ E) / (B ⬝ᵥ B) ∧
      drift E B ⬝ᵥ drift E B < 1 := by
  have hp : 0 < B ⬝ᵥ B := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hm
  have h : drift E B ⬝ᵥ drift E B = (E ⬝ᵥ E) / (B ⬝ᵥ B) := by
    rw [drift, smul_dotProduct, dotProduct_smul, cross_dot_cross, he, zero_mul, sub_zero]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨?_, h, h.trans_lt ((div_lt_one hp).mpr hm)⟩
  rw [drift, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
    he, zero_smul, zero_sub, smul_neg, inv_smul_smul₀ hp.ne', add_neg_cancel]

variable {P : SpaceTime 3 → Tensor} {U : SpaceTime 3 → Form} {x : SpaceTime 3}

/-- Ideal induction from dF = 0 and the covariant perfect-conductor law.
B is the coordinate flux density, so lapse and shift need not be constant.
The transport velocity is uⁱ/u⁰. -/
theorem induction (hs : ∀ y i j, P y i j = -P y j i) (h : closed P x)
    (hi : ∀ᶠ y in 𝓝 x, force (P y) (U y) = 0 ∧ U y time ≠ 0) (i : Fin 3) :
    ∂_ time (axial P i) x = curl3 (fun j y => (velocity (U y) ⨯₃ b (P y)) j) i x := by
  have e (j : Fin 3) : electric P j =ᶠ[𝓝 x]
      fun y => -(velocity (U y) ⨯₃ b (P y)) j :=
    hi.mono fun y hy => congrFun (ideal_electric (hs y) hy.1 hy.2) j
  rw [faraday hs h]
  unfold curl3
  rw [deriv_congr_nhds _ (e (i+2)), deriv_congr_nhds _ (e (i+1)),
    deriv_neg_at, deriv_neg_at]
  ring

/-- The induction equation in conservative flux form. The antisymmetry
of vⁱ Bʲ − vʲ Bⁱ is the source of the magnetic constraint cancellation. -/
theorem induction_flux (hs : ∀ y i j, P y i j = -P y j i) (h : closed P x)
    (hi : ∀ᶠ y in 𝓝 x, force (P y) (U y) = 0 ∧ U y time ≠ 0) (i : Fin 3) :
    ∂_ time (axial P i) x =
      ∑ j, ∂_ (space j) (fun y => velocity (U y) i * axial P j y -
        velocity (U y) j * axial P i y) x := by
  rw [induction hs h hi, Fin.sum_univ_three]
  let f (i j : Fin 3) (y : SpaceTime 3) :=
    velocity (U y) i * axial P j y - velocity (U y) j * axial P i y
  have diag (i : Fin 3) : ∂_ (space i) (f i i) x = 0 := by simp [f]
  have flip (i j : Fin 3) : ∂_ (space j) (f i j) x = -∂_ (space j) (f j i) x := by
    rw [show f i j = fun y => - f j i y from funext fun _ => (neg_sub _ _).symm]
    exact deriv_neg_at _ _ _
  change _ = ∂_ (space 0) (f i 0) x + ∂_ (space 1) (f i 1) x + ∂_ (space 2) (f i 2) x
  fin_cases i
  · change ∂_ (space 1) (f 0 1) x - ∂_ (space 2) (f 2 0) x =
      ∂_ (space 0) (f 0 0) x + ∂_ (space 1) (f 0 1) x + ∂_ (space 2) (f 0 2) x
    rw [diag, flip 0 2, zero_add, sub_eq_add_neg]
  · change ∂_ (space 2) (f 1 2) x - ∂_ (space 0) (f 0 1) x =
      ∂_ (space 0) (f 1 0) x + ∂_ (space 1) (f 1 1) x + ∂_ (space 2) (f 1 2) x
    rw [diag, flip 1 0, add_zero, sub_eq_add_neg, add_comm]
  · change ∂_ (space 0) (f 2 0) x - ∂_ (space 1) (f 1 2) x =
      ∂_ (space 0) (f 2 0) x + ∂_ (space 1) (f 2 1) x + ∂_ (space 2) (f 2 2) x
    rw [diag, flip 2 1, add_zero, sub_eq_add_neg]

end PhyslibElectromagnetism.Curved.Plasma
