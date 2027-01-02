/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Reconstruction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FinCases

/-!
# Real harmonic electromagnetic fields on the Schwarzschild exterior

The sum of the two quadrature potentials represents the real part of
a wave with time factor exp(−iωt). We verify both Maxwell equations on
the whole regular exterior with sin θ > 0, including nodal points.
The chart order is (t,r,θ,φ) with signature (−,+,+,+) and G = c = 1.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Angular SpaceTime Filter Set Topology

variable {l : ℕ} {M ω : ℝ} {m n : Mode} {x : SpaceTime 3}

/-- A real field potential obtained by adding two separated modes. -/
def superpose (l : ℕ) (m n : Mode) (x : SpaceTime 3) (i : Idx) :=
  potential l m x i + potential l n x i

/-- Harmonic oscillator equation for the time factor of the constructed
mode, with arbitrary time phase. -/
theorem harmonic (M ω δ : ℝ) (q : ℝ → ℝ × ℝ) (t : ℝ) :
    deriv (deriv (mode M ω δ q).T) t = -ω^2 * (mode M ω δ q).T t := by
  have d (s : ℝ) : HasDerivAt (fun t => ω*t + δ) ω s := by
    simpa using (((hasDerivAt_id' s).const_mul ω).add_const δ)
  have ht : deriv (mode M ω δ q).T = fun s => -Real.sin (ω*s + δ) * ω :=
    funext fun s => (d s).cos.deriv
  rw [ht, ((d t).sin.fun_neg.mul_const ω).deriv]
  change _ = -ω^2 * Real.cos (ω*t + δ)
  ring

private theorem regular_exterior (hM : 0 < M) (hr : 2*M < radius x)
    (ha : 0 < Real.sin (polar x)) : x ∈ regular (schwarzschild M) :=
  ⟨(lt_trans (by positivity : 0 < 2*M) hr).ne', (exterior_lapse hM hr).ne', ha.ne'⟩

private theorem inverse_diff (hM : 0 < M) (hr : 2*M < radius x)
    (ha : 0 < Real.sin (polar x)) (i j : Idx) :
    DifferentiableAt ℝ (fun y => ginvComp (schwarzschild M) y i j) x := by
  have hx := regular_exterior hM hr ha
  have dr : DifferentiableAt ℝ radius x := differentiableAt_coord _ _
  have df : DifferentiableAt ℝ (fun y => (schwarzschild M).metricFn (radius y)) x :=
    (schwarzschild_differentiableAt M hx.1).comp x dr
  by_cases hij : i = j
  · subst j
    rcases i with i | i
    · simp only [ginvComp_tt]
      exact (df.inv hx.2.1).neg
    · fin_cases i
      · exact df
      · change DifferentiableAt ℝ (fun y =>
          ginvComp (schwarzschild M) y (Sum.inr 1) (Sum.inr 1)) x
        simp only [ginvComp_thetatheta]
        exact (dr.pow 2).inv (pow_ne_zero _ hx.1)
      · change DifferentiableAt ℝ (fun y =>
          ginvComp (schwarzschild M) y (Sum.inr 2) (Sum.inr 2)) x
        simp only [ginvComp_phiphi]
        exact ((dr.pow 2).mul (differentiable_sin_polar_sq x)).inv
          (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ ha.ne'))
  · simp only [ginvComp_off _ _ hij]
    exact differentiableAt_const _

private theorem potential_smooth (hm : solution l m M ω) (hr : 2*M < radius x) (i : Idx) :
    ContDiffAt ℝ 2 (fun y => potential l m y i) x := by
  by_cases hi : i = (Sum.inr 2 : Idx)
  · simp only [hi, potential, ite_true, product, radius, polar]
    exact (((m.time.comp (contDiff_coord _ 2)).contDiffAt.mul
      ((hm _ hr).1.comp x (contDiffAt_coord _ 2 x))).mul
      ((profile_smooth l).comp (contDiff_coord _ 2)).contDiffAt)
  · simp [potential, hi, contDiffAt_const]

private theorem density_diff (hM : 0 < M) (hr : 2*M < radius x)
    (ha : 0 < Real.sin (polar x)) (hm : solution l m M ω) (i j : Idx) :
    DifferentiableAt ℝ (fun y => flux Radial.weight (ginvComp (schwarzschild M))
      (field (potential l m)) y i j) x := by
  have dr : DifferentiableAt ℝ radius x := differentiableAt_coord _ _
  have dp : DifferentiableAt ℝ polar x := differentiableAt_coord _ _
  have dw : DifferentiableAt ℝ Radial.weight x :=
    (dr.pow 2).mul ((Real.differentiableAt_sin.abs ha.ne').comp x dp)
  have d (a b : Idx) := inverse_diff hM hr ha a b
  exact dw.mul (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    ((d i a).mul (d j b)).mul ((deriv_differentiableAt a (potential_smooth hm hr b)).sub
      (deriv_differentiableAt b (potential_smooth hm hr a))))

private theorem density_sum (hm : solution l m M ω) (hn : solution l n M ω)
    (hr : 2*M < radius x) (i j : Idx) :
    let H := flux Radial.weight (ginvComp (schwarzschild M))
    H (field (superpose l m n)) x i j =
      H (field (potential l m)) x i j + H (field (potential l n)) x i j := by
  have a (i : Idx) := (potential_smooth hm hr i).differentiableAt (by decide)
  have b (i : Idx) := (potential_smooth hn hr i).differentiableAt (by decide)
  have e (k u : Idx) : field (superpose l m n) x k u =
      field (potential l m) x k u + field (potential l n) x k u := by
    simp only [field, curl, superpose, deriv_add_at _ (a _) (b _)]
    ring
  simp only [flux, raise, e, mul_add, Finset.sum_add_distrib]

/-- Both source-free Maxwell equations for a sum of harmonic quadratures,
without a restriction to non-nodes or to either asymptotic region. -/
theorem maxwell (hM : 0 < M) (hm : solution l m M ω) (hn : solution l n M ω)
    (tm : ∀ t, deriv (deriv m.T) t = -ω^2 * m.T t)
    (tn : ∀ t, deriv (deriv n.T) t = -ω^2 * n.T t)
    (hr : 2*M < radius x) (ha : 0 < Real.sin (polar x)) :
    closed (field (superpose l m n)) x ∧
      ∀ j, divergence (flux Radial.weight (ginvComp (schwarzschild M))
        (field (superpose l m n))) x j = 0 := by
  have hx := regular_exterior hM hr ha
  have df := schwarzschild_differentiableAt M hx.1
  let H := flux Radial.weight (ginvComp (schwarzschild M))
  have v {u : Mode} (hu : solution l u M ω)
      (tu : ∀ t, deriv (deriv u.T) t = -ω^2 * u.T t) (j : Idx) :
      divergence (H (field (potential l u))) x j = 0 := by
    unfold H
    rw [Multipole.divergence_eq l u (hu _ hr).1 hx ha df ω (tu _)]
    simp [(hu _ hr).2]
  refine ⟨bianchi (fun i => (potential_smooth hm hr i).add (potential_smooth hn hr i)), ?_⟩
  intro j
  suffices divergence (H (field (superpose l m n))) x j =
      divergence (H (field (potential l m))) x j + divergence (H (field (potential l n))) x j by
    rw [v hm tm, v hn tn, add_zero] at this
    exact this
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun y => H (field (superpose l m n)) y i j) =ᶠ[𝓝 x]
      fun y => H (field (potential l m)) y i j + H (field (potential l n)) y i j := by
    have dr : ContinuousAt radius x := (differentiableAt_coord _ _).continuousAt
    filter_upwards [dr.eventually (Ioi_mem_nhds hr)] with y hy
    exact density_sum hm hn hy i j
  exact (deriv_congr_nhds i e).trans
    (deriv_add_at i (density_diff hM hr ha hm i j) (density_diff hM hr ha hn i j))

end PhyslibElectromagnetism.Curved.Interaction
