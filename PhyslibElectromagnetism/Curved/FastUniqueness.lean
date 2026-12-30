/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastCone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Causal uniqueness and well-posedness for smooth transverse waves

The cone inequality compares two classical solutions even when both
Riemann invariants vary. An initial interval determines the solution
inside its future domain of dependence. The characteristic construction
then gives a unique classical evolution for smooth simple-wave data.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

variable {I : Set ℝ} {L : Law} {t T z r K : ℝ}

namespace Classical

variable (F G : Classical L I)

/-- L² stability on the evolving domain of dependence for two classical
solutions, assuming bounds on the controlling spatial gradients. -/
theorem stability (ho : IsOpen I) (hi : Icc 0 T ⊆ I) (hT : 0 ≤ T) (hr : T < r)
    (hg : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (z-r) (z+r), F.Gradients G K s x) :
    localEnergy (F.energy G) z r T ≤
      exp (8*K*T) * localEnergy (F.energy G) z r 0 :=
  cone (F.energy G) (F.flux G) ho hi hT hr (fun s _ => F.causal G s)
    (fun s hs x hx => F.production G (hi hs) (hg s hs x hx))

/-- The gradient bound needed for the energy estimate always exists
on a compact rectangle inside the time strip. -/
theorem bounded (hi : Icc 0 T ⊆ I) (z r : ℝ) :
    ∃ K, ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (z-r) (z+r), F.Gradients G K s x := by
  obtain ⟨a, ha⟩ := (F.R.velocity F.S).space.bound hi (z-r) (z+r)
  obtain ⟨b, hb⟩ := (F.S.velocity F.R).space.bound hi (z-r) (z+r)
  obtain ⟨c, hc⟩ := G.R.space.bound hi (z-r) (z+r)
  obtain ⟨d, hd⟩ := G.S.space.bound hi (z-r) (z+r)
  refine ⟨max (max a b) (max c d), fun s hs x hx => ?_⟩
  exact ⟨(ha s hs x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hb s hs x hx).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (hc s hs x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hd s hs x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Equality of both invariants on the initial interval propagates to
the entire shrinking interval. No smallness is imposed on the data. -/
theorem domain (ho : IsOpen I) (hi : Icc 0 T ⊆ I) (hT : 0 ≤ T) (hr : T < r)
    (h : ∀ x ∈ Icc (z-r) (z+r),
      F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x)
    (x : ℝ) (hx : x ∈ Icc (z-(r-T)) (z+(r-T))) :
    F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x := by
  obtain ⟨K, hg⟩ := F.bounded G hi z r
  have hle := F.stability G ho hi hT hr hg
  have he : localEnergy (F.energy G) z r 0 = 0 := by
    unfold localEnergy
    rw [sub_zero]
    have hz : EqOn ((F.energy G).val 0) (fun _ => 0) (uIcc (z-r) (z+r)) := by
      rw [uIcc_of_le (by linarith : z-r ≤ z+r)]
      intro u hu
      rw [energy_eq, (h u hu).1, (h u hu).2]
      ring
    rw [intervalIntegral.integral_congr hz]
    simp
  rw [he, mul_zero] at hle
  have hn : (F.energy G).val T x ≤ 0 := by
    by_contra! hp
    exact (intervalIntegral.integral_pos (by linarith : z-(r-T) < z+(r-T))
      (((F.energy G).cont.slice (hi (right_mem_Icc.mpr hT))).continuousOn)
      (fun u _ => F.nonneg G T u) ⟨x, hx, hp⟩).not_ge hle
  rw [energy_eq] at hn
  constructor
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (F.R.val T x - G.R.val T x), sq_nonneg (F.S.val T x - G.S.val T x)]))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (F.R.val T x - G.R.val T x), sq_nonneg (F.S.val T x - G.S.val T x)]))

/-- Uniqueness among all classical solutions on the strip, including
competitors with neither Riemann invariant assumed constant. -/
theorem unique (ho : IsOpen I) (hi : Icc 0 T ⊆ I) (hT : 0 ≤ T)
    (h : ∀ x, F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x) (x : ℝ) :
    F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x :=
  F.domain G (z := x) (r := T+1) ho hi hT (by linarith) (fun u _ => h u) x
    (by constructor <;> linarith)

end Classical

namespace Data

/-- Common open time interval on each bounded set of slopes. -/
def strip (K : ℝ) := {s : ℝ | |s| * K < 1}

/-- Continuous dependence of the lifespan on the slope bound is
expressed here by a strict open time condition. -/
theorem strip_open (K : ℝ) : IsOpen (strip K) :=
  isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const

/-- Existence in the full transverse system for C¹ simple-wave data
with bounded derivative. -/
def evolve (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (hb : ∀ ξ, |_root_.deriv D.R ξ| ≤ K) : Classical L (strip K) :=
  D.classical L h (fun _ hs => ⟨_, D.lifespan hb hs⟩)

/-- The nonlinear Cauchy problem has a solution and every classical
competitor agrees at all future times in the common strip. -/
theorem well_posed (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (hb : ∀ ξ, |_root_.deriv D.R ξ| ≤ K) :
    ∃ F : Classical L (strip K),
      (∀ x, F.R.val 0 x = D.R x ∧ F.S.val 0 x = D.S) ∧
      ∀ G : Classical L (strip K), (∀ x, G.R.val 0 x = D.R x ∧ G.S.val 0 x = D.S) →
      ∀ T ∈ strip K, 0 ≤ T → ∀ x,
        F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x := by
  let F := D.evolve L h hb
  have h₀ (x : ℝ) : F.R.val 0 x = D.R x ∧ F.S.val 0 x = D.S := by
    have he : foot D.V 0 x = x := by simpa [ray] using D.causal.hit 0 x
    exact ⟨congrArg D.R he, rfl⟩
  refine ⟨F, h₀, ?_⟩
  intro G hg T hT ht x
  have hk := (abs_nonneg _).trans (hb 0)
  have hi : Icc 0 T ⊆ strip K := by
    intro s hs
    exact (mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2 : |s| ≤ |T|) hk).trans_lt hT
  exact F.unique G (strip_open _) hi ht (fun u => ⟨(h₀ u).1.trans (hg u).1.symm,
    (h₀ u).2.trans (hg u).2.symm⟩) x

end Data


end PhyslibElectromagnetism.Curved.Fast
