/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.BianchiMaxwell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The nonlinear Einstein–Maxwell–fluid initial-value problem

On each proper-time interval, compare covariant equations in an
axisymmetric Bianchi I chart with the autonomous flow. In this sector
matter is comoving and neutral and the magnetic field points along the
symmetry axis. The input equations use total stress conservation,
baryon conservation, ideal induction and Einstein gravity with Λ = 0.
The material energy equation follows from total conservation. There
is no assumption of a separately conserved thermal energy density.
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

variable {a b t₀ : ℝ}

/-- Material and electromagnetic stress satisfy the full covariant
balance law at an event. The potential is A = m x dy. -/
def balanced (γ : ℝ) (f : ℝ → State) (m : ℝ) (z : SpaceTime 3) :=
  Gravity.conserved (chart f)
    (Magnetofluid.matter (chart f) comoving (lift f energy) (lift f (pressure γ)))
    (field (potential m)) z

/-- Classical solution in the homogeneous sector. The speed variables
H and K are logarithmic derivatives. A single constant m specifies a
common potential for Maxwell's equations and total stress conservation.
The equations are tested throughout the open spacetime patch. -/
structure Solution (γ : ℝ) (f : ℝ → State) (a b : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Ioo a b)
  positive : ∀ s ∈ Ioo a b, Physical (f s)
  rates : ∀ s ∈ Ioo a b, Kinematic f s
  gravity : ∀ z ∈ patch a b, ∀ i j,
    (chart f).einsteinComp z i j = 8 * Real.pi * total γ (f (z T₀)) i j
  induction : ∀ z ∈ patch a b, closed (fun y => magnetic (f (y T₀))) z
  baryons : ∀ z ∈ patch a b,
    Magnetofluid.continuity (chart f) comoving (lift f (fun x => x 4)) z
  coupling : ∃ m, ∀ z ∈ patch a b, field (potential m) z = magnetic (f (z T₀)) ∧
    balanced γ f m z

/-- The potential also obeys both the inhomogeneous field equations
with zero current and the compact Maxwell variational principle. -/
theorem Solution.maxwell (h : Solution γ f a b) :
    ∃ m, Curved.stationary (patch a b) (Gravity.weight (chart f)) (chart f).ginvComp
      (field (potential m)) (fun _ _ => 0) ∧
    ∀ z ∈ patch a b, field (potential m) z = magnetic (f (z T₀)) ∧
      Plasma.force (field (potential m) z) (Magnetofluid.velocity (chart f) comoving z) = 0 ∧
      ∀ j, divergence (flux (Gravity.weight (chart f)) (chart f).ginvComp
        (field (potential m))) z j = 0 := by
  obtain ⟨m, hm⟩ := h.coupling
  refine ⟨m, stationary h.positive h.smooth m, fun z hz => ⟨(hm z hz).1, ?_, ?_⟩⟩
  · rw [(hm z hz).1, funext (velocity f z)]
    exact ideal _
  · exact source_free (h.positive _ hz)
      ((h.smooth.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by decide)) m

private theorem balance_iff (γ m : ℝ) (hp : ∀ t ∈ Ioo a b, Physical (f t))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hz : z ∈ patch a b)
    (hk : Kinematic f (z T₀)) (dv : HasDerivAt f v (z T₀))
    (he : field (potential m) z = magnetic (f (z T₀))) :
    balanced γ f m z ↔
      Magnetofluid.energy (chart f) comoving (lift f energy) (lift f (pressure γ)) z = 0 := by
  have hr := regular (z := z) (hp _ hz) (hf.contDiffAt (isOpen_Ioo.mem_nhds hz))
  have df : DifferentiableAt ℝ (fun y : SpaceTime 3 => f (y T₀)) z := by
    simpa only [Function.comp_def] using dv.differentiableAt.comp z (differentiableAt_coord T₀ z)
  have de : DifferentiableAt ℝ (lift f energy) z :=
    (differentiableAt_pi.mp df 4).add (differentiableAt_pi.mp df 5)
  have dp : DifferentiableAt ℝ (lift f (pressure γ)) z :=
    (differentiableAt_pi.mp df 5).const_mul (γ-1)
  have hi : Plasma.force (field (potential m) z)
      (Magnetofluid.velocity (chart f) comoving z) = 0 := by
    rw [he, funext (velocity f z)]
    exact ideal _
  unfold balanced
  rw [Magnetofluid.conserved_iff_dynamics hr (action_regular hp hf m) (stationary hp hf m)
    hz (smooth_potential m z) (u := comoving) (fun _ => differentiableAt_const _)
    (Filter.Eventually.of_forall (unit f)) de dp hi]
  exact and_iff_left fun j => by simp [euler hr hk dv γ, Plasma.force]

private theorem read_solution (h : Solution γ f a b) (ht : t ∈ Ioo a b) :
    Evolves γ f t ∧ constraint (f t) = 0 := by
  let y : SpaceTime 3 := ⟨fun _ => t⟩
  have hy : y ∈ patch a b := ht
  have hp : Physical (f (y T₀)) := h.positive _ ht
  have hk : ∀ᶠ s in 𝓝 (y T₀), Kinematic f s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) h.rates
  let v := _root_.deriv f t
  have dv : HasDerivAt f v (y T₀) :=
    ((h.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  obtain ⟨hc, hH, hK⟩ := (einstein_iff (z := y) hp hk dv γ).mp (h.gravity y hy)
  have hB := (induction_iff (z := y) hp hk.self_of_nhds dv).mp (h.induction y hy)
  obtain ⟨m, hm⟩ := h.coupling
  have he := (balance_iff γ m h.positive h.smooth hy hk.self_of_nhds dv
    (hm y hy).1).mp (hm y hy).2
  have hr := regular (z := y) hp (h.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht))
  obtain ⟨hn, hU⟩ := (balances_iff hr hk.self_of_nhds dv γ).mp ⟨h.baryons y hy, he⟩
  have ds (i : Fin 7) := hasDerivAt_pi.mp dv i
  refine ⟨evolves_iff.mpr ⟨(h.rates t ht).1, (h.rates t ht).2, ?_, ?_, ?_, ?_, ?_⟩, hc⟩
  · exact hH ▸ ds 2
  · exact hK ▸ ds 3
  · exact hn ▸ ds 4
  · exact hU ▸ ds 5
  · exact hB ▸ ds 6

/-- Every classical solution satisfies the autonomous system and
every orbit with physical, constrained initial data solves the
covariant equations. No condition at a later time is imposed on the
Hamiltonian residual. -/
theorem solution_iff (ht₀ : t₀ ∈ Ioo a b) :
    Solution γ f a b ↔ Physical (f t₀) ∧ constraint (f t₀) = 0 ∧
      ∀ t ∈ Ioo a b, Evolves γ f t := by
  constructor
  · exact fun h => ⟨h.positive _ ht₀, (read_solution h ht₀).2,
      fun _ ht => (read_solution h ht).1⟩
  rintro ⟨hp₀, hc₀, hf⟩
  have hp (s : ℝ) (hs : s ∈ Ioo a b) : Physical (f s) := physical hf ht₀ hp₀ hs
  have hs := twice hf
  have dh (z : SpaceTime 3) (hz : z ∈ patch a b) :
      HasDerivAt f (rhs γ (f (z T₀))) (z T₀) := hf _ hz
  have hk (z : SpaceTime 3) (hz : z ∈ patch a b) :
      ∀ᶠ s in 𝓝 (z T₀), Kinematic f s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun s hu => (hf s hu).kinematic
  have ht (z : SpaceTime 3) (hz : z ∈ patch a b) :
      Magnetofluid.continuity (chart f) comoving (lift f (fun x => x 4)) z ∧
      Magnetofluid.energy (chart f) comoving (lift f energy) (lift f (pressure γ)) z = 0 := by
    have hr := regular (z := z) (hp _ hz) (hs.contDiffAt (isOpen_Ioo.mem_nhds hz))
    exact (balances_iff hr (hf _ hz).kinematic (dh z hz) γ).mpr ⟨rfl, rfl⟩
  refine ⟨hs, hp, fun _ ht => (hf _ ht).kinematic, ?_, ?_, fun z hz => (ht z hz).1, ?_⟩
  · intro z hz
    exact (einstein_iff (z := z) (hp _ hz) (hk z hz) (dh z hz) γ).mpr
      ⟨propagate hf ht₀ hz (hp _ hz) hc₀, rfl, rfl⟩
  · intro z hz
    exact (induction_iff (z := z) (hp _ hz) (hf _ hz).kinematic (dh z hz)).mpr rfl
  · let m := f t₀ 0 ^ 2 * f t₀ 6
    refine ⟨m, ?_⟩
    intro z hz
    have he : field (potential m) z = magnetic (f (z T₀)) := by
      funext i j
      exact (field_eq m z i j).trans (congrArg (· * axial i j)
        (conservation hf ht₀ (show z T₀ ∈ Ioo a b from hz)).2.2.symm)
    exact ⟨he, (balance_iff γ m hp hs hz (hf _ hz).kinematic (dh z hz) he).mpr (ht z hz).2⟩

/-- Uniqueness among solutions of the spacetime equations in this
sector, on the entire shared interval. -/
theorem Solution.unique {g : ℝ → State} (hf : Solution γ f a b) (hg : Solution γ g a b)
    (ht : t₀ ∈ Ioo a b) (he : f t₀ = g t₀) : EqOn f g (Ioo a b) :=
  Bianchi.unique ((solution_iff ht).mp hf).2.2 ((solution_iff ht).mp hg).2.2 ht he

/-- All constrained data in the ball of a locally Lipschitz flow solve
the covariant initial-value problem on its common time interval.
Use flow_exists to construct F, and Flow.joint for joint continuity. -/
theorem Flow.solution (F : Flow γ x t₀) {y : State} (hy : y ∈ closedBall x F.radius)
    (hp : Physical y) (hc : constraint y = 0) :
    Solution γ (F.run y) (t₀-F.duration) (t₀+F.duration) := by
  have ht : t₀ ∈ Ioo (t₀-F.duration) (t₀+F.duration) :=
    ⟨sub_lt_self _ F.time_pos, lt_add_of_pos_right _ F.time_pos⟩
  exact (solution_iff ht).mpr ⟨by rwa [F.initial y hy], by rwa [F.initial y hy], F.solves y hy⟩

end PhyslibElectromagnetism.Curved.Bianchi
