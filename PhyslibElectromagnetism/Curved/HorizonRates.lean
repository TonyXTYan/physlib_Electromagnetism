/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RadialEnd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for a pair of horizon coordinates

For varying U and V with UV tending to a finite limit, control of the
logarithmic rate of either component or of their ratio suffices to
bound both magnitudes. These alternatives will handle the two signs
of radial momentum as well as critical orbits.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open Set Filter Topology

variable {T z c : ℝ} {U V : ℝ → ℝ}

/-- Logarithmic rate of an individual signed horizon coordinate. -/
def logRate (V : ℝ → ℝ) (t : ℝ) := deriv V t / V t

/-- Eventual smoothness to first order and nonvanishing. -/
def live (T : ℝ) (V : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[<] T, DifferentiableAt ℝ V t ∧ V t ≠ 0

/-- Both coordinate magnitudes have finite limits. -/
def ends (T : ℝ) (U V : ℝ → ℝ) :=
  ∃ u v, Tendsto (fun t => |U t|) (𝓝[<] T) (𝓝 u) ∧ Tendsto (fun t => |V t|) (𝓝[<] T) (𝓝 v)

/-- A regular logarithmic rate on either branch controls the other by UV. -/
theorem one_rate (hu : live T U) (hz : Tendsto (fun t => U t * V t) (𝓝[<] T) (𝓝 z))
    (h : Tendsto (logRate U) (𝓝[<] T) (𝓝 c)) : ends T U V := by
  obtain ⟨b,hb,ht⟩ := log_end (r := U) (d := deriv U)
    (hu.mono fun _ hx => hx.1.hasDerivAt) (hu.mono fun _ hx => hx.2) h
  refine ⟨b, |z|/b, ht, (hz.abs.div ht hb.ne').congr' ?_⟩
  filter_upwards [hu] with t hx
  simp only [Pi.div_apply, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hx.2)]

private theorem square_end (hu : live T U) (hv : live T V)
    (hz : Tendsto (fun t => U t * V t) (𝓝[<] T) (𝓝 z))
    (h : Tendsto (fun t => logRate U t - logRate V t) (𝓝[<] T) (𝓝 c)) :
    ∃ u, Tendsto (fun t => |U t|) (𝓝[<] T) (𝓝 u) := by
  let d (t : ℝ) := Real.log (U t) - Real.log (V t)
  obtain ⟨l,hl⟩ := limit_end (r := d) (v := fun t => logRate U t - logRate V t)
    ((hu.and hv).mono fun t hx =>
      (hx.1.1.hasDerivAt.log hx.1.2).sub (hx.2.1.hasDerivAt.log hx.2.2)) h
  have hd : Tendsto (fun t => Real.exp (d t)) (𝓝[<] T) (𝓝 (Real.exp l)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hl
  refine ⟨_, (hd.mul hz.abs).sqrt.congr' ?_⟩
  filter_upwards [hu,hv] with t ht hs
  change Real.sqrt (Real.exp (d t) * |U t * V t|) = |U t|
  rw [show Real.exp (d t) = |U t| / |V t| by
    unfold d; rw [Real.exp_sub, Real.exp_log_eq_abs ht.2, Real.exp_log_eq_abs hs.2]]
  rw [abs_mul, show |U t| / |V t| * (|U t| * |V t|) = |U t|^2 by
    have hn := abs_ne_zero.mpr hs.2
    field_simp]
  exact Real.sqrt_sq (abs_nonneg _)

/-- The difference of the two rates suffices even when neither rate
is bounded separately, as at a critical bifurcation crossing. -/
theorem difference_rate (hu : live T U) (hv : live T V)
    (hz : Tendsto (fun t => U t * V t) (𝓝[<] T) (𝓝 z))
    (h : Tendsto (fun t => logRate U t - logRate V t) (𝓝[<] T) (𝓝 c)) : ends T U V := by
  obtain ⟨u,hu'⟩ := square_end hu hv hz h
  obtain ⟨v,hv'⟩ := square_end hv hu (z := z) (hz.congr (fun _ => mul_comm _ _))
    (c := -c) (h.neg.congr fun _ => neg_sub _ _)
  exact ⟨u, v, hu', hv'⟩

end PhyslibElectromagnetism.Curved.Kruskal
