/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.NullMetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The axial electromagnetic impulse in a Schwarzschild null chart

With source tortoise distance a, put Aφ = R Uℓ(cos θ)/2 in the
causal interior. Here R is constructed by the null Volterra series
and Uℓ is the axial Maxwell harmonic. We differentiate A in the
four-dimensional chart, raise both indices and verify every vacuum
Maxwell equation. The reduced wave impulse has a weak source on the
characteristic corner. The classical statements here exclude the
wavefront after imposing retardation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Chart
open Angular Filter SpaceTime
open scoped SpaceTime Topology

local notation "U" => (Sum.inl 0 : Idx)
local notation "V" => (Sum.inr 0 : Idx)
local notation "P" => (Sum.inr 1 : Idx)
local notation "F" => (Sum.inr 2 : Idx)

variable {M : ℝ} {l : ℕ} {x : SpaceTime 3}

/-- Scalar amplitude times its angular factor in null coordinates. -/
def mode (Y : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x : SpaceTime 3) :=
  Y (x U,x V) * g (x P)

private theorem partial_mode {Y : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hY : Differentiable ℝ Y) (hg : HasDerivAt g g' (x P)) (i : Idx) :
    ∂_ i (mode Y g) x =
      ((if i = U then _root_.deriv (fun u => Y (u,x V)) (x U) else 0) +
       (if i = V then _root_.deriv (fun v => Y (x U,v)) (x V) else 0)) * g (x P) +
      Y (x U,x V) * (g' * (if i = P then 1 else 0)) := by
  have hy : DifferentiableAt ℝ (fun y : SpaceTime 3 => Y (y U,y V)) x :=
    (hY _).comp x ((differentiableAt_coord U x).prodMk (differentiableAt_coord V x))
  have hp : DifferentiableAt ℝ (fun y : SpaceTime 3 => g (y P)) x :=
    hg.differentiableAt.comp x (differentiableAt_coord P x)
  unfold mode
  rw [deriv_mul_at i hy hp, deriv_comp_coord_pair (fun u v => Y (u,v)) U V x (by decide) hy,
    deriv_comp_coord _ _ P x hg]

/-- Interior potential continued smoothly through the characteristic
edges before applying the causal support condition. -/
def potential (M a : ℝ) (l : ℕ) (x : SpaceTime 3) (i : Idx) :=
  if i = F then mode (fun z => riemann (barrier M l) (a,z) / 2) (profile l) x else 0

/-- The retarded potential with the actual front discontinuity. -/
def retarded (M a : ℝ) (l : ℕ) (x : SpaceTime 3) (i : Idx) :=
  if i = F then green (barrier M l) a (x U) (x V) * profile l (x P) else 0

/-- Smoothness of all components of the interior potential. -/
theorem smooth_potential (hM : 0 < M) (hl : 0 < l) (a : ℝ) (i : Idx) :
    ContDiff ℝ 2 (fun y => potential M a l y i) := by
  by_cases hi : i = F
  · simp only [potential, hi, ite_true, mode]
    exact (((riemann_c2 (barrier_c1 hM l) (barrier_bound hM hl) a).div_const 2).comp
      ((contDiff_coord U 2).prodMk (contDiff_coord V 2))).mul
      ((profile_smooth l).comp (contDiff_coord P 2))
  · simp [potential, hi, contDiff_const]

private def column (M a : ℝ) (l : ℕ) (i : Idx) : SpaceTime 3 → ℝ :=
  if i = U then mode (fun z => dv (barrier M l) (a,z) / (-2)) (factor l)
  else if i = V then mode (fun z => du (barrier M l) (a,z) / (-2)) (factor l)
  else if i = P then mode (fun z => density (barrier M l) (a,z) / (-eigen l)) (polarFlux l)
  else fun _ => 0

private theorem column_eq (hM : 0 < M) (hl : 0 < l) (a : ℝ)
    (hs : 0 < Real.sin (x P)) (i : Idx) :
    flux (volume M a) (inverse M a) (field (potential M a l)) x i F =
      column M a l i x := by
  obtain ⟨hr,hf⟩ := positive hM a x
  have hn : eigen l ≠ 0 := by unfold eigen; positivity
  have hy := ((riemann_c2 (barrier_c1 hM l) (barrier_bound hM hl) a).div_const
    (2:ℝ)).differentiable (by decide)
  obtain ⟨hu,hv⟩ := first (barrier_continuous hM l) (barrier_bound hM hl) a (x U) (x V)
  have ht := partial_mode (x := x) hy (profile_deriv l (x P))
  have hc : density (barrier M l) (a,x U,x V) =
      -(eigen l * f M a x / r M a x ^ 2) / 4 * riemann (barrier M l) (a,x U,x V) := rfl
  rw [flux, raised]
  have hi : i = U ∨ i = V ∨ i = P ∨ i = F := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [other, Equiv.swap_apply_def, entry, volume, field, curl, potential, ht,
      deriv_const_at, (hu.div_const 2).deriv, (hv.div_const 2).deriv, column] <;>
    simp only [mode, profile_eq, hc] <;> field_simp
  ring

private theorem column_derivatives (hM : 0 < M) (hl : 0 < l) (a : ℝ) (x : SpaceTime 3) :
    ∂_ U (column M a l U) x + ∂_ V (column M a l V) x + ∂_ P (column M a l P) x = 0 ∧
    ∀ j, ∂_ F (column M a l j) x = 0 := by
  have hv := barrier_c1 hM l
  have h := barrier_bound hM hl
  obtain ⟨hu,hw⟩ := gradient_c1 hv h a
  obtain ⟨h₁,h₂⟩ := mixed hv.continuous h a (x U) (x V)
  have hd : ContDiff ℝ 1 (fun z : ℝ × ℝ => density (barrier M l) (a,z)) :=
    (((hv.comp (contDiff_const.add ((contDiff_snd.sub contDiff_fst).div_const 2))).neg).div_const 4).mul
      ((riemann_c2 hv h a).of_le (by decide))
  have hF := (factor_diff l (x P)).hasDerivAt
  have hU := partial_mode (x := x) ((hw.div_const (-2:ℝ)).differentiable (by decide)) hF
  have hV := partial_mode (x := x) ((hu.div_const (-2:ℝ)).differentiable (by decide)) hF
  have hP := partial_mode (x := x) ((hd.div_const (-eigen l)).differentiable (by decide))
    (polarFlux_deriv l (x P))
  constructor
  · have hn : eigen l ≠ 0 := by unfold eigen; positivity
    simp [column, hU, hV, hP, (h₁.div_const (-2)).deriv, (h₂.div_const (-2)).deriv]
    field_simp
    ring
  · intro j
    unfold column
    split_ifs <;> simp [hU, hV, hP, deriv_const_at]

/-- The interior continuation is an exact source-free solution of both
Maxwell equations evaluated as four-dimensional chart derivatives. -/
theorem vacuum (hM : 0 < M) (hl : 0 < l) (a : ℝ) (hs : 0 < Real.sin (x P)) :
    closed (field (potential M a l)) x ∧
    ∀ j, divergence (flux (volume M a) (inverse M a) (field (potential M a l))) x j = 0 := by
  refine ⟨bianchi (fun i => (smooth_potential hM hl a i).contDiffAt), ?_⟩
  have nh : ∀ᶠ y in 𝓝 x, 0 < Real.sin (y P) :=
    (Real.continuous_sin.continuousAt.comp (differentiableAt_coord P x).continuousAt).eventually
      (lt_mem_nhds hs)
  have hd (i : Idx) :
      (fun y => flux (volume M a) (inverse M a) (field (potential M a l)) y i F) =ᶠ[𝓝 x]
        column M a l i :=
    nh.mono (fun _ hy => column_eq hM hl a hy i)
  obtain ⟨he,hφ⟩ := column_derivatives hM hl a x
  intro j
  by_cases hj : j = F
  · subst j
    have four (g : Idx → ℝ) : ∑ i, g i = g U + (g V + (g P + g F)) := by
      simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
    rw [divergence, four]
    simp only [deriv_congr_nhds _ (hd _), hφ, add_zero, ← add_assoc]
    exact he
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = F
    · subst i
      have e : (fun y => flux (volume M a) (inverse M a) (field (potential M a l)) y F j) =ᶠ[𝓝 x]
          fun y => -column M a l j y := by
        filter_upwards [hd j] with y hy
        rw [← hy]
        unfold flux
        rw [raise_skew _ _ (field_skew (potential M a l) y) F j, mul_neg]
      rw [deriv_congr_nhds _ e, deriv_neg_at, hφ, neg_zero]
    · have e : (fun y => flux (volume M a) (inverse M a) (field (potential M a l)) y i j) =
          fun _ => 0 := by
        have hh (k : Idx) (hk : k ≠ F) : other k ≠ F := by
          fin_cases k <;> first | decide | exact (hk rfl).elim
        funext y
        simp [flux, raised, field, curl, potential, hh i hi, hh j hj, deriv_const_at]
      rw [e, deriv_const_at]


private theorem field_local {A B : SpaceTime 3 → Form} (he : A =ᶠ[𝓝 x] B) :
    field A =ᶠ[𝓝 x] field B := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  funext i j
  exact congrArg₂ (· - ·) (deriv_congr_nhds i (hy.mono fun _ e => congrFun e j))
    (deriv_congr_nhds j (hy.mono fun _ e => congrFun e i))

/-- The retarded field vanishes strictly outside the causal future. -/
theorem outside (M a : ℝ) (l : ℕ) (hx : x U < 0 ∨ x V < 0) :
    field (retarded M a l) =ᶠ[𝓝 x] 0 := by
  have hn : ∀ᶠ y in 𝓝 x, y U < 0 ∨ y V < 0 := by
    rcases hx with hu|hv
    · exact ((differentiableAt_coord U x).continuousAt.eventually
        (gt_mem_nhds hu)).mono fun _ h => Or.inl h
    · exact ((differentiableAt_coord V x).continuousAt.eventually
        (gt_mem_nhds hv)).mono fun _ h => Or.inr h
  have he : retarded M a l =ᶠ[𝓝 x] (fun _ _ => 0) := by
    filter_upwards [hn] with y hy
    have hh : ¬ (0 ≤ y U ∧ 0 ≤ y V) :=
      fun h => hy.elim h.1.not_gt h.2.not_gt
    funext i
    simp [retarded, green, hh]
  filter_upwards [field_local he] with y hy
  rw [hy]
  funext i j
  simp [field, curl, deriv_const_at]

/-- Maxwell's homogeneous and inhomogeneous equations for the
causal impulse strictly inside the future null cone. -/
theorem retarded_vacuum (hM : 0 < M) (hl : 0 < l) (a : ℝ)
    (hs : 0 < Real.sin (x P)) (hu : 0 < x U) (hv : 0 < x V) :
    closed (field (retarded M a l)) x ∧
    ∀ j, divergence (flux (volume M a) (inverse M a) (field (retarded M a l))) x j = 0 := by
  have he : retarded M a l =ᶠ[𝓝 x] potential M a l := by
    filter_upwards [(differentiableAt_coord U x).continuousAt.eventually (lt_mem_nhds hu),
      (differentiableAt_coord V x).continuousAt.eventually (lt_mem_nhds hv)] with y hy hz
    funext i
    simp [retarded, green, hy.le, hz.le, potential, mode]
  have hf := field_local he
  obtain ⟨hc,hd⟩ := vacuum hM hl a hs
  constructor
  · intro i j k
    have H (p q : Idx) : (fun y => field (retarded M a l) y p q) =ᶠ[𝓝 x]
        fun y => field (potential M a l) y p q :=
      hf.mono fun _ e => congrFun (congrFun e p) q
    rw [deriv_congr_nhds i (H j k), deriv_congr_nhds j (H k i), deriv_congr_nhds k (H i j)]
    exact hc i j k
  · intro j
    rw [← hd j]
    exact Finset.sum_congr rfl fun i _ => deriv_congr_nhds i
      (hf.mono fun _ e => by simp only [flux, e])

end PhyslibElectromagnetism.Curved.NullGreen.Chart
