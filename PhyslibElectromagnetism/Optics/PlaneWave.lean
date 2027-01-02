/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Paraxial

/-!
# A family of oblique plane waves

Use the Cartesian xz plane of incidence, E along y and peak phasors with
exp(−iωt). The medium has unit permittivity and permeability in the chosen
units. Wave numbers are in rad/m and angular frequency in rad/s.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.PlaneWave
open Space Maxwell3D Paraxial
local notation "Vec" => EuclideanSpace ℝ (Fin 3)

private def phase (K : Fin 3 → ℝ) : Space 3 →L[ℝ] ℝ :=
  (Space.basis.toBasis.constr ℝ K).toContinuousLinearMap

private theorem basis_phase (K : Fin 3 → ℝ) (j : Fin 3) :
    phase K (Space.basis j) = K j := by
  change Space.basis.toBasis.constr ℝ K (Space.basis.toBasis j) = _
  simp

private def cosQ (K : Fin 3 → ℝ) (V : Vec) (x : Space 3) := Real.cos (phase K x) • V
private def sinQ (K : Fin 3 → ℝ) (V : Vec) (x : Space 3) := Real.sin (phase K x) • V

private theorem planeQ (K : Fin 3 → ℝ) (V : Vec) (x : Space 3) :
    plane K (cosQ K V) (sinQ K V) x := by
  intro i j
  change fderiv ℝ (fun y => Real.sin (phase K y) * V i) x (Space.basis j) =
    K j * (Real.cos (phase K x) * V i)
  rw [(((phase K).hasFDerivAt (x := x)).sin.mul_const (V i)).fderiv]
  simp [basis_phase]
  ring

private def wave (K : Fin 3 → ℝ) (ω : ℝ) (V : Vec) (t : ℝ) (x : Space 3) :=
  Real.cos (phase K x - ω*t) • V

private theorem wave_eq (K : Fin 3 → ℝ) (ω : ℝ) (V : Vec) :
    instant ω (cosQ K V) (sinQ K V) = wave K ω V := by
  ext t x i
  simp [wave, instant, cosQ, sinQ, Real.cos_sub]
  ring

private theorem grad (K : Fin 3 → ℝ) (ω : ℝ) (V : Vec) (t : ℝ) (x : Space 3) (i j : Fin 3) :
    Space.deriv j (fun y => wave K ω V t y i) x =
      -Real.sin (phase K x - ω*t) * K j * V i := by
  change fderiv ℝ (fun y => Real.cos (phase K y - ω*t) * V i) x (Space.basis j) = _
  rw [((((phase K).hasFDerivAt (x := x)).sub_const (ω*t)).cos.mul_const (V i)).fderiv]
  simp [basis_phase]
  ring

private theorem dt (K : Fin 3 → ℝ) (ω : ℝ) (V : Vec) (t : ℝ) (x : Space 3) :
    _root_.deriv (fun s => wave K ω V s x) t =
      (Real.sin (phase K x - ω*t) * ω) • V := by
  have h := (((((hasDerivAt_id' t).const_mul ω).const_sub (phase K x)).cos).smul_const V).deriv
  simpa [wave] using h

/-- Any nonzero frequency with u² + v² = ω² gives real harmonic quadratures
solving all four Maxwell equations everywhere. The cosine electric field
at the origin is nonzero. The choice (u,v,ω) = (3,4,5) is oblique. -/
theorem oblique (u v ω : ℝ) (hω : ω ≠ 0) (hd : u^2 + v^2 = ω^2) :
    ∃ A B C D : Space 3 → Vec, A 0 ≠ 0 ∧
      ∀ x, laws 1 1 (instant ω A B) (instant ω C D) x ∧
        plane ![u,0,v] A B x ∧ plane ![u,0,v] C D x := by
  let K := ![u,0,v]
  let E : Vec := WithLp.toLp 2 ![0,ω,0]
  let H : Vec := WithLp.toLp 2 ![-v,0,u]
  refine ⟨cosQ K E, sinQ K E, cosQ K H, sinQ K H, ?_, fun x =>
    ⟨?_, planeQ K E x, planeQ K H x⟩⟩
  · intro h
    have he := congrArg (fun w : Vec => w 1) h
    simp [cosQ, E, hω] at he
  · rw [wave_eq, wave_eq]
    intro t
    rw [dt, dt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Space.div, Fin.sum_univ_three, grad, E, K]
    · simp [Space.div, Fin.sum_univ_three, grad, H, K]
      ring
    · ext i
      fin_cases i <;> simp [Space.curl, grad, E, H, K, Fin.reduceAdd] <;> ring
    · ext i
      fin_cases i <;> simp [Space.curl, grad, E, H, K, Fin.reduceAdd]
      linear_combination Real.sin (phase K x - ω*t) * hd

/-- Concrete nonzero witness at the origin for the hypotheses of
`Paraxial.dispersion` at an oblique angle. -/
theorem three_four_five :
    ∃ A B C D : Space 3 → Vec, laws 1 1 (instant 5 A B) (instant 5 C D) 0 ∧
      plane ![3,0,4] A B 0 ∧ plane ![3,0,4] C D 0 ∧ A 0 ≠ 0 := by
  obtain ⟨A, B, C, D, ha, h⟩ := oblique 3 4 5 (by norm_num) (by norm_num)
  exact ⟨A, B, C, D, (h 0).1, (h 0).2.1, (h 0).2.2, ha⟩

end PhyslibElectromagnetism.PlaneWave
