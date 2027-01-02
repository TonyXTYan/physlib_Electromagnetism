/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.MHDSpectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Global plane propagation for the linearised system

For arbitrary differentiable divergence-free data depending on n·x
construct the full solution by translating seven physical modes.
The Cauchy data and the two derivatives satisfy the original symmetric
principal equations. The coefficient frame and background are frozen
and the propagation normal is arbitrary.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.MHD
open Set Filter Metric
open scoped NNReal Topology

open Real Matrix Slice

variable {n : Vec} {U : Background}

/-- Differential equation tested against every constant physical
amplitude. The state itself takes values in the Gauss subspace. -/
def PlaneSolution (U : Background) (n : Vec) (f : ℝ → ℝ → Transverse n) : Prop :=
  ∀ t x, ∃ u v : Transverse n,
    HasDerivAt (fun s => f s x) u t ∧ HasDerivAt (f t) v x ∧
    ∀ D, energy U D (decode u.val) + transport U n D (decode v.val) = 0

/-- Evolution in characteristic coordinates. -/
def propagate (b : Module.Basis (Fin 7) ℝ (Transverse n)) (σ : Fin 7 → ℝ)
    (g : ℝ → Transverse n) (t x : ℝ) :=
  ∑ i, b.coord i (g (x - σ i * t)) • b i

private theorem cancel {b : Module.Basis (Fin 7) ℝ (Transverse n)} {σ : Fin 7 → ℝ}
    (m : ∀ i, Mode U n (decode (b i).val) (σ i)) (a : Fin 7 → ℝ) (D : Amplitude) :
    energy U D (decode (∑ i, (a i * -σ i) • b i : Transverse n).val) +
      transport U n D (decode (∑ i, a i • b i : Transverse n).val) = 0 := by
  let d : Columns := (D.p, D.v, D.b, D.s)
  let Q : Transverse n →ₗ[ℝ] ℝ :=
    { toFun := fun x => energy U (decode x.val) D
      map_add' := fun x y => energy_add U x.val y.val d
      map_smul' := fun r x => energy_scale U r x.val d }
  let F : Transverse n →ₗ[ℝ] ℝ :=
    { toFun := fun x => transport U n (decode x.val) D
      map_add' := fun x y => transport_add U n x.val y.val d
      map_smul' := fun r x => transport_scale U n r x.val d }
  rw [(symmetric U n D _).1, (symmetric U n D _).2]
  change Q (∑ i, (a i * -σ i) • b i) + F (∑ i, a i • b i) = 0
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have he : σ i * Q (b i) = F (b i) := by
    have h := (m i).test D
    rw [(symmetric U n D _).1, (symmetric U n D _).2] at h
    exact h
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← he]
  ring

private theorem translated (b : Module.Basis (Fin 7) ℝ (Transverse n)) (σ : Fin 7 → ℝ)
    (m : ∀ i, Mode U n (decode (b i).val) (σ i))
    (g : ℝ → Transverse n) (hg : Differentiable ℝ g) :
    PlaneSolution U n (propagate b σ g) := by
  intro t x
  let a := fun i => b.coord i (_root_.deriv g (x - σ i*t))
  have hd (i) : HasDerivAt (fun r => b.coord i (g r)) (a i) (x - σ i*t) :=
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp_hasDerivAt _
      (hg _).hasDerivAt
  refine ⟨_, _, ?_, ?_, cancel m a⟩
  · refine HasDerivAt.fun_sum (A := fun i s => b.coord i (g (x - σ i*s)) • b i)
      (fun i _ => ?_)
    have h := (hd i).comp t (((hasDerivAt_id' t).const_mul (σ i)).const_sub x)
    simpa only [Function.comp_def, mul_one, smul_zero, zero_add] using h.fun_smul (hasDerivAt_const t (b i))
  · refine HasDerivAt.fun_sum (A := fun i y => b.coord i (g (y - σ i*t)) • b i)
      (fun i _ => ?_)
    have h := (hd i).comp x ((hasDerivAt_id' x).sub_const (σ i*t))
    simpa only [Function.comp_def, mul_one, smul_zero, zero_add] using h.fun_smul (hasDerivAt_const x (b i))

/-- The frozen three-dimensional principal system admits a global plane
evolution for arbitrary differentiable Gauss data. Equality of data in
the past light interval implies equality at the event. -/
theorem plane_evolution (U : Background) (hn : n ⬝ᵥ n = 1) :
    ∃ run : (ℝ → Transverse n) → ℝ → ℝ → Transverse n,
      (∀ g x, run g 0 x = g x) ∧
      (∀ g, Differentiable ℝ g → PlaneSolution U n (run g)) ∧
      (∀ g h t x, EqOn g h (Icc (x - |t|) (x + |t|)) → run g t x = run h t x) := by
  obtain ⟨b, σ, _, h⟩ := physical_spectrum U hn
  refine ⟨propagate b σ, ?_, translated b σ (fun i => (h i).1), ?_⟩
  · intro g x
    simp [propagate, Module.Basis.coord_apply]
  · intro g f t x he
    apply Finset.sum_congr rfl
    intro i _
    have hv : |σ i * t| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg t) (h i).2.1.le
    rw [he (show x - σ i*t ∈ Icc (x - |t|) (x + |t|) from by
      constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2])]


end PhyslibElectromagnetism.Curved.MHD
