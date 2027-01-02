/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.LegendreSlopes
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Complex.Basic

/-!
# Completeness of the polynomial factors

Multiply by x = cos θ and use the fixed-order degree recurrence.
Every moment of a continuous functional annihilating all derivatives
must vanish. Weierstrass approximation then gives uniqueness on the
closed polar interval. This step is independent of the area weight.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

/-- Closed interval of the vertical coordinate on the unit sphere. -/
abbrev Latitude := Icc (-1 : ℝ) 1

/-- Restrict a polynomial derivative to the full polar interval. -/
def poly (l k : ℕ) : C(Latitude, ℝ) :=
  ⟨fun x => D l k x, (D_smooth l k 0).continuous.comp continuous_subtype_val⟩

/-- The coordinate function on the polar interval. -/
def vertical : C(Latitude, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

private theorem next (k : ℕ) :
    vertical * poly k k = (1/(2*(k : ℝ)+1)) • poly (k+1) k := by
  obtain ⟨c,_,e⟩ := diagonal k
  ext x
  have h := D_up k k x
  rw [show D k (k+1) = deriv (D k k) from rfl,e,deriv_const] at h
  change (x : ℝ) * D k k x = 1/(2*(k : ℝ)+1) * D (k+1) k x
  rw [e]
  field_simp
  linear_combination -h

private theorem interior (l k : ℕ) :
    vertical * poly (l+1) k =
      (((l : ℝ)+2-k)/(2*l+3)) • poly (l+2) k + (((l : ℝ)+1+k)/(2*l+3)) • poly l k := by
  ext x
  change (x : ℝ) * D (l+1) k x =
    (((l : ℝ)+2-k)/(2*l+3))*D (l+2) k x + (((l : ℝ)+1+k)/(2*l+3))*D l k x
  field_simp
  linear_combination D_bonnet l k x

variable {k : ℕ} (T : C(Latitude, ℝ) →L[ℝ] ℂ)

/-- Vanishing on the fixed-order degree sequence forces every
monomial moment to vanish. -/
theorem moments (h : ∀ n, T (poly (k+n) k) = 0) (m : ℕ) : T (vertical^m) = 0 := by
  have a (p n : ℕ) : T (vertical^p * poly (k+n) k) = 0 := by
    induction p generalizing n with
    | zero => simpa using h n
    | succ p ih =>
      rw [pow_succ, mul_assoc]
      cases n with
      | zero =>
        rw [Nat.add_zero,next,mul_smul_comm,map_smul,ih 1,smul_zero]
      | succ n =>
        rw [← Nat.add_assoc,interior,mul_add,mul_smul_comm,mul_smul_comm,map_add,
          map_smul,map_smul,Nat.add_assoc,ih (n+2),ih n,smul_zero,smul_zero,add_zero]
  obtain ⟨c,hc,e⟩ := diagonal k
  have he : poly k k = c • (1 : C(Latitude, ℝ)) := by
    ext x
    change D k k x = c * 1
    rw [e,mul_one]
  have b := a m 0
  rw [Nat.add_zero,he,mul_smul_comm,mul_one,map_smul] at b
  exact (smul_eq_zero.mp b).resolve_left hc.ne'

/-- The polynomial factors of all degrees ℓ ≥ k form a total
family for continuous linear tests at each fixed order. -/
theorem total (h : ∀ n, T (poly (k+n) k) = 0) (f : C(Latitude, ℝ)) : T f = 0 := by
  have hm (p : Polynomial ℝ) : T (Polynomial.toContinuousMapOnAlgHom Latitude p) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
    | monomial n c =>
      have he : Polynomial.toContinuousMapOnAlgHom Latitude (Polynomial.monomial n c) =
          c • vertical^n := by
        ext x
        change Polynomial.eval x.val (Polynomial.monomial n c) = c * x.val^n
        rw [Polynomial.eval_monomial]
      rw [he,map_smul,moments T h,smul_zero]
  have hf : f ∈ closure (polynomialFunctions Latitude : Set C(Latitude, ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure _ _ f
  rw [polynomialFunctions_coe] at hf
  refine closure_minimal (t := {g | T g = 0}) ?_ (isClosed_eq T.continuous continuous_const) hf
  rintro _ ⟨p,rfl⟩
  exact hm p

end PhyslibElectromagnetism.Curved.Angular
