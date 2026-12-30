/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDSymmetry
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Complete real characteristic basis in three spatial dimensions

Use the physical energy as an inner product. The flux operator is
self-adjoint in this geometry, so Mathlib's spectral theorem gives an
energy-orthonormal basis even at multiple eigenvalues. All eight speeds
are real and strictly subluminal. The symmetric extension includes the
stationary magnetic divergence degree of freedom.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

private def bilinear {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E → E → ℝ)
    (hs : ∀ u v, B u v = B v u)
    (ha : ∀ u v w, B (u+v) w = B u w + B v w)
    (hm : ∀ r : ℝ, ∀ u v, B (r • u) v = r * B u v) :
    LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ B ha hm
    (fun u v w => by rw [hs, ha, hs v u, hs w u])
    (fun r u v => by rw [hs, hm, hs v u, smul_eq_mul])

private theorem diagonalise {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : Module.finrank ℝ E = d)
    (Q F : LinearMap.BilinForm ℝ E)
    (hq : ∀ u v, Q u v = Q v u) (hf : ∀ u v, F u v = F v u)
    (hp : ∀ u : E, u ≠ 0 → 0 < Q u u) :
    ∃ b : Module.Basis (Fin d) ℝ E, ∃ σ : Fin d → ℝ,
      (∀ i j, Q (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i v, σ i * Q v (b i) = F v (b i)) := by
  have definite (x : E) (h : Q x x = 0) : x = 0 := by
    by_contra hne
    exact (hp x hne).ne' h
  have nd : Q.Nondegenerate :=
    ⟨fun x hx => definite x (hx x), fun x hx => definite x (hx x)⟩
  let T : E →ₗ[ℝ] E := (Q.toDual nd).symm.toLinearMap.comp F
  have he (u v : E) : Q (T u) v = F u v := by
    have hh : Q.toDual nd (T u) = F u := (Q.toDual nd).apply_symm_apply (F u)
    exact congrArg (fun a : Module.Dual ℝ E => a v) hh
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => Q x y
      conj_inner_symm := fun x y => by simpa using hq y x
      re_inner_nonneg := fun x => by
        change 0 ≤ Q x x
        by_cases hz : x = 0
        · simp [hz]
        · exact (hp x hz).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := definite }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  have hT : T.IsSymmetric := by
    intro u v
    change Q (T u) v = Q u (T v)
    rw [he, hq u, he, hf]
  let e := hT.eigenvectorBasis hd
  refine ⟨e.toBasis, hT.eigenvalues hd, fun i j => ?_, fun i v => ?_⟩
  · exact e.inner_eq_ite i j
  · change hT.eigenvalues hd i * Q v (e i) = F v (e i)
    have hg : T (e i) = (hT.eigenvalues hd i) • (e i) := by
      simp [e]
    rw [hf, ← he, hg, hq, map_smul]
    rfl

/-- There is a complete real characteristic basis for every unit normal.
Normalisation is in the same physical energy for all directions, with
no singular denominators at parallel, transverse or zero magnetic field. -/
theorem spectrum (U : Background) {n : Vec} (hn : n ⬝ᵥ n = 1) :
    ∃ b : Module.Basis (Fin 8) ℝ Columns, ∃ σ : Fin 8 → ℝ,
      (∀ i j, energy U (decode (b i)) (decode (b j)) = if i = j then 1 else 0) ∧
      ∀ i, Mode U n (decode (b i)) (σ i) ∧ |σ i| < 1 := by
  let Q := bilinear (fun u v => energy U (decode u) (decode v))
    (fun _ _ => (symmetric U n _ _).1) (energy_add U) (energy_scale U)
  let F := bilinear (fun u v => transport U n (decode u) (decode v))
    (fun _ _ => (symmetric U n _ _).2) (transport_add U n) (transport_scale U n)
  have hd : Module.finrank ℝ Columns = 8 := by
    simp [Columns, Vec, Module.finrank_prod]
  obtain ⟨b, σ, hb, hσ⟩ := diagonalise hd Q F
    (fun _ _ => (symmetric U n _ _).1) (fun _ _ => (symmetric U n _ _).2)
    (fun _ h => energy_pos U (active h))
  refine ⟨b, σ, hb, fun i => ?_⟩
  have hm : Mode U n (decode (b i)) (σ i) := by
    apply mode_iff.mpr
    intro D
    exact hσ i (D.p, D.v, D.b, D.s)
  exact ⟨hm, hm.subluminal hn (active (b.ne_zero i))⟩



/-- Magnetic divergence symbol in direction n. -/
def divergence (n : Vec) : Module.Dual ℝ Columns where
  toFun u := n ⬝ᵥ u.2.2.1
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- The divergence-free state space at fixed spatial frequency. -/
abbrev Transverse (n : Vec) := LinearMap.ker (divergence n)

/-- The Gauss constraint removes exactly one degree of freedom at
each nonzero unit frequency. -/
theorem rank {n : Vec} (hn : n ⬝ᵥ n = 1) :
    Module.finrank ℝ (Transverse n) = 7 := by
  have hne : divergence n ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun he ((0, 0, n, 0) : Columns)
    exact one_ne_zero (hn.symm.trans hz)
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [show Module.finrank ℝ Columns = 8 by simp [Columns, Vec, Module.finrank_prod]] at hd
  exact Nat.add_right_cancel hd

private theorem decode_active {n : Vec} (v : Transverse n) (hv : v ≠ 0) :
    Active (decode v.val) :=
  active (fun h => hv (Subtype.ext h))

private theorem restricted_mode {U : Background} {n : Vec} {σ : ℝ}
    (hn : n ⬝ᵥ n = 1) (u : Transverse n)
    (h : ∀ d : Transverse n,
      σ * energy U (decode d.val) (decode u.val) =
        transport U n (decode d.val) (decode u.val)) :
    Mode U n (decode u.val) σ := by
  have h₀ : n ⬝ᵥ (decode u.val).b = 0 := u.property
  have h₁ : n ⬝ᵥ induction n (decode u.val).v U.B = 0 := by
    simp [induction, dotProduct, Fin.sum_univ_three]
    ring
  apply mode_iff.mpr
  intro D
  let z : Columns := (D.p, D.v, D.b - (n ⬝ᵥ D.b) • n, D.s)
  have hz : z ∈ Transverse n := by
    change n ⬝ᵥ (D.b - (n ⬝ᵥ D.b) • n) = 0
    rw [dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
  have he : energy U (decode z) (decode u.val) = energy U D (decode u.val) := by
    simp only [energy, decode, z, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    change n ⬝ᵥ u.val.2.2.1 = 0 at h₀
    rw [h₀, mul_zero, sub_zero]
  have ht : transport U n (decode z) (decode u.val) = transport U n D (decode u.val) := by
    simp only [transport, decode, z, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    change n ⬝ᵥ induction n u.val.2.1 U.B = 0 at h₁
    rw [h₁, mul_zero, sub_zero]
  rw [← he, ← ht]
  exact h ⟨z,hz⟩

/-- A complete basis of seven *physical* waves at every unit frequency.
Gauss is enforced even on the stationary modes. In particular there is
no need to assume distinct roots or exclude degenerate directions. -/
theorem physical_spectrum (U : Background) {n : Vec} (hn : n ⬝ᵥ n = 1) :
    ∃ b : Module.Basis (Fin 7) ℝ (Transverse n), ∃ σ : Fin 7 → ℝ,
      (∀ i j, energy U (decode (b i).val) (decode (b j).val) =
        if i = j then 1 else 0) ∧
      ∀ i, Mode U n (decode (b i).val) (σ i) ∧ |σ i| < 1 ∧
        n ⬝ᵥ (decode (b i).val).b = 0 := by
  let Q := bilinear (fun u v : Transverse n => energy U (decode u.val) (decode v.val))
    (fun _ _ => (symmetric U n _ _).1) (fun _ _ _ => energy_add U _ _ _)
    (fun _ _ _ => energy_scale U _ _ _)
  let F := bilinear (fun u v : Transverse n => transport U n (decode u.val) (decode v.val))
    (fun _ _ => (symmetric U n _ _).2) (fun _ _ _ => transport_add U n _ _ _)
    (fun _ _ _ => transport_scale U n _ _ _)
  obtain ⟨b, σ, hb, hσ⟩ := diagonalise (rank hn) Q F
    (fun _ _ => (symmetric U n _ _).1) (fun _ _ => (symmetric U n _ _).2)
    (fun u h => energy_pos U (decode_active u h))
  refine ⟨b, σ, hb, fun i => ?_⟩
  have hm := restricted_mode (U := U) (σ := σ i) hn (b i) (hσ i)
  exact ⟨hm, hm.subluminal hn (decode_active _ (b.ne_zero i)), (b i).property⟩

end PhyslibElectromagnetism.Curved.MHD
