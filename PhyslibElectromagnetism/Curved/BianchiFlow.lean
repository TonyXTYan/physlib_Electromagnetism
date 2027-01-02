/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Bianchi
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Well-posedness in the homogeneous sector

The autonomous polynomial field has a flow on a common open interval
for every initial state in a ball. The Lipschitz constant in the initial
state is uniform in time. Baryon conservation prevents a finite solution
from reaching a zero scale factor, and the gas law preserves positivity
of internal energy. Only the initial data are subject to the physical
inequalities and Hamiltonian constraint.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Bianchi
open Set Filter Metric
open scoped NNReal Topology

variable {γ t a b t₀ : ℝ} {f g : ℝ → State} {x : State}

/-- Any solution is continuous at its evolution times. -/
theorem Evolves.cont (h : Evolves γ f t) : ContinuousAt f t :=
  HasDerivAt.continuousAt h

/-- Flow on a data ball with a time interval independent of the initial
state in that ball. The norm on data is the maximum component norm. -/
structure Flow (γ : ℝ) (x : State) (t₀ : ℝ) where
  radius : ℝ
  duration : ℝ
  control : ℝ≥0
  run : State → ℝ → State
  data_pos : 0 < radius
  time_pos : 0 < duration
  initial : ∀ y ∈ closedBall x radius, run y t₀ = y
  solves : ∀ y ∈ closedBall x radius, ∀ t ∈ Ioo (t₀-duration) (t₀+duration),
    Evolves γ (run y) t
  stability : ∀ t ∈ Ioo (t₀-duration) (t₀+duration),
    LipschitzOnWith control (fun y => run y t) (closedBall x radius)

/-- Existence with uniform Lipschitz dependence on initial data,
from the Mathlib Picard–Lindelöf construction. -/
theorem flow_exists (γ : ℝ) (x : State) (t₀ : ℝ) : Nonempty (Flow γ x t₀) := by
  obtain ⟨d, hd, A, r, L, K, hr, hp⟩ :=
    IsPicardLindelof.of_contDiffAt_one ((smooth γ).contDiffAt (x := x))
  obtain ⟨F, hF, C, hC⟩ :=
    (hp t₀).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨⟨r, d, C, F, hr, hd, fun y hy => (hF y hy).1, ?_,
    fun t ht => hC t (Ioo_subset_Icc_self ht)⟩⟩
  intro y hy s hs
  exact ((hF y hy).2 s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- The solution map is jointly continuous in the initial state and time. -/
theorem Flow.joint (F : Flow γ x t₀) :
    ContinuousOn (Function.uncurry F.run)
      (closedBall x F.radius ×ˢ Ioo (t₀-F.duration) (t₀+F.duration)) := by
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ F.control _ F.stability
  exact fun y hy t ht => (F.solves y hy t ht).cont.continuousWithinAt

/-- Uniqueness holds on every common open interval, without assuming
that competing solutions remain inside the local construction ball. -/
theorem unique (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (hg : ∀ s ∈ Ioo a b, Evolves γ g s) (ht₀ : t₀ ∈ Ioo a b)
    (he : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  have h (s : ℝ) (hs : s ∈ Ioo a b) :
      ∀ᶠ u in 𝓝[Ioo a b] s, f s = g s ↔ f u = g u := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have cf := (hf s hs).cont
    have cg := (hg s hs).cont
    by_cases eq : f s = g s
    · obtain ⟨K, U, hu, hl⟩ :=
        ((smooth γ).contDiffAt (x := f s)).exists_lipschitzOnWith
      have hgU : U ∈ 𝓝 (g s) := eq ▸ hu
      have hh : f =ᶠ[𝓝 s] g := by
        refine ODE_solution_unique_of_eventually (v := fun _ => rhs γ) (s := fun _ => U)
          (Filter.Eventually.of_forall fun _ => hl) ?_ ?_ eq
        · filter_upwards [isOpen_Ioo.mem_nhds hs, cf.preimage_mem_nhds hu] with u h₁ h₂
          exact ⟨hf u h₁, h₂⟩
        · filter_upwards [isOpen_Ioo.mem_nhds hs, cg.preimage_mem_nhds hgU] with u h₁ h₂
          exact ⟨hg u h₁, h₂⟩
      exact hh.mono fun _ hu => iff_of_true eq hu
    · have hh := (cf.sub cg).eventually_ne (sub_ne_zero.mpr eq)
      exact hh.mono fun _ hu => iff_of_false eq (sub_ne_zero.mp hu)
  intro t ht
  exact (isPreconnected_Ioo.induction₂ (fun s u => f s = g s ↔ f u = g u) h
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht₀ ht).mp he

private theorem no_zero (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (h₀ : t₀ ∈ Ioo a b) (hp : Physical (f t₀)) (ht : t ∈ Ioo a b) :
    f t 0 ≠ 0 ∧ f t 1 ≠ 0 ∧ f t 4 ≠ 0 := by
  have h := (conservation hf h₀ ht).2.1
  have hpos : 0 < volume (f t) * f t 4 := by
    rw [h]
    exact mul_pos (mul_pos (sq_pos_of_pos hp.1) hp.2.1) hp.2.2.1
  simpa [volume, mul_ne_zero_iff, and_assoc] using hpos.ne'

private theorem positive {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo a b))
    (hne : ∀ s ∈ Ioo a b, q s ≠ 0) (h₀ : t₀ ∈ Ioo a b)
    (hp : 0 < q t₀) (ht : t ∈ Ioo a b) : 0 < q t := by
  by_contra! h
  obtain ⟨s, hs, hq⟩ := isPreconnected_Ioo.intermediate_value ht h₀ hq ⟨h, hp.le⟩
  exact hne s hs hq

/-- The adiabatic constant UV^γ is conserved on any interval
with nonzero volume V. -/
theorem adiabatic (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (hv : ∀ s ∈ Ioo a b, volume (f s) ≠ 0)
    (h₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    f t 5 * volume (f t)^γ = f t₀ 5 * volume (f t₀)^γ := by
  let q := fun s => f s 5 * volume (f s)^γ
  have dq (s) (hs : s ∈ Ioo a b) : HasDerivAt q 0 s := by
    obtain ⟨_, _, _, _, _, hU, _⟩ := evolves_iff.mp (hf s hs)
    have hV := (volume_rate (hf s hs)).rpow_const (p := γ) (Or.inl (hv s hs))
    convert hU.fun_mul hV using 1
    rw [Real.rpow_sub_one (hv s hs)]
    have he := hv s hs
    field_simp
    ring
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hs => (dq _ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (dq _ hs).deriv) ht h₀

/-- Positivity of all four physical variables propagates throughout
an arbitrary open interval on which the state solves the system. -/
theorem physical (hf : ∀ s ∈ Ioo a b, Evolves γ f s)
    (h₀ : t₀ ∈ Ioo a b) (hp : Physical (f t₀)) (ht : t ∈ Ioo a b) : Physical (f t) := by
  have hc (i : Fin 7) : ContinuousOn (fun s => f s i) (Ioo a b) :=
    fun _ hs => ((continuous_apply i).continuousAt.comp (hf _ hs).cont).continuousWithinAt
  have hn := fun s (hs : s ∈ Ioo a b) => no_zero hf h₀ hp hs
  have hA := positive (hc 0) (fun s hs => (hn s hs).1) h₀ hp.1 ht
  have hD := positive (hc 1) (fun s hs => (hn s hs).2.1) h₀ hp.2.1 ht
  have hn' := positive (hc 4) (fun s hs => (hn s hs).2.2) h₀ hp.2.2.1 ht
  refine ⟨hA, hD, hn', ?_⟩
  have he := adiabatic hf (fun s hs =>
    mul_ne_zero (pow_ne_zero 2 (hn s hs).1) (hn s hs).2.1) h₀ ht
  have hpos : 0 < f t 5 * volume (f t)^γ := by
    rw [he]
    exact mul_pos hp.2.2.2 (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hp.1) hp.2.1) γ)
  exact pos_of_mul_pos_left hpos
    (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hA) hD) γ).le

/-- A family of constrained data with arbitrary signed magnetic field,
positive n and U, and strictly positive transverse expansion H. -/
theorem admissible {n U H : ℝ} (hn : 0 < n) (hU : 0 < U) (hH : 0 < H) (B : ℝ) :
    ∃ x : State, Physical x ∧ constraint x = 0 ∧
      x 2 = H ∧ x 4 = n ∧ x 5 = U ∧ x 6 = B := by
  let K := (8*Real.pi*(n+U) + B^2 - H^2)/(2*H)
  refine ⟨![1,1,H,K,n,U,B], ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact ⟨one_pos, one_pos, hn, hU⟩
  · change H^2 + 2*H*K - 8*Real.pi*(n+U) - B^2 = 0
    unfold K
    field_simp
    ring

end PhyslibElectromagnetism.Curved.Bianchi
