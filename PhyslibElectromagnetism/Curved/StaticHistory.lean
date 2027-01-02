/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.StaticTail
public import PhyslibElectromagnetism.Curved.LinetUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static vacuum history and electrostatic point splitting

This is a conditional matching theorem. The proper-time cut is fixed.
Suppose that, up to a local C² gauge, the integrated interior potential
per unit source charge is the regular static vacuum addition to the
bare Copson solution. Impose a neutral hole, a constant horizon trace
and decay at infinity. These hypotheses determine the integrated field
and the radial self-force, with no numerical tail input. Derivation of
the static vacuum representation from a retarded Green bitensor remains
a separate problem.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SelfForce.Static
open GeneralRelativity.Metrics.Spherical Filter Set Copson
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)

private theorem local_field {x : SpaceTime 3} {A : SpaceTime 3 → Form} {Q : ℝ}
    {χ : SpaceTime 3 → ℝ} (hχ : ContDiffAt ℝ 2 χ x) (hr : radius x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ j, A y j = Radial.potential Q y j + ∂_ j χ y) :
    field A x = Radial.radial (Q / radius x ^ 2) := by
  have hd : ∀ i, DifferentiableAt ℝ (fun y => Radial.potential Q y i) x := by
    intro i
    by_cases hi : i = T₀
    · simp only [Radial.potential, hi, ite_true]
      have hc : ContDiffAt ℝ 2 (fun y => -Q / radius y) x :=
        contDiffAt_const.div (Lorentz.Vector.coordCLM R₁).contDiff.contDiffAt hr
      exact hc.differentiableAt (by decide)
    · simp [Radial.potential, hi, differentiableAt_const]
  rw [← Radial.coulomb Q hr, ← gauge hχ hd]
  funext i j
  exact congrArg₂ (· - ·) (SpaceTime.deriv_congr_nhds i (he.mono fun _ hy => hy j))
    (SpaceTime.deriv_congr_nhds j (he.mono fun _ hy => hy i))

/-- For a dominated history with a static regular vacuum representative,
an inner neutral sphere and the two L² traces force the measured reaction
to equal the Smith–Will limit from symmetric splitting at b ± s in areal
radius. The angular cosine z can use a rotated polar axis. -/
theorem static_matching {M a s τ : ℝ} (q : ℝ) {x : SpaceTime 3} (h : Exterior M x)
    {K : Kernel} (hd : Dominated K τ (line M x τ))
    {w p u d : ℝ → ℝ → ℝ} (hv : Vacuum M w p u d)
    (hs : 2*M < s) (hb : s < radius x)
    (hc : enclosed M (radius x) 1 0 s - (∫ y in (-1 : ℝ)..1, p s y) / 2 = 0)
    (hH : Tendsto (discrepancy (fun t y => w t y - a)) (𝓝[>] (2*M)) (𝓝 0))
    (hfar : Tendsto (discrepancy w) atTop (𝓝 0))
    {χ z : SpaceTime 3 → ℝ} (hχ : ContDiffAt ℝ 2 χ (line M x τ))
    (he : ∀ᶠ y in 𝓝 (line M x τ), z y ∈ Icc (-1) 1 ∧ ∀ j,
      history K τ y j = (if j = T₀ then -w (radius y) (z y) else 0) + ∂_ j χ y) :
    (∀ i j, (∫ t in Iio τ, field (fun y => K y t) (line M x τ) i j) =
      Radial.radial (M / radius x ^ 3) i j) ∧
    measured M q K x τ = q^2*M / radius x ^ 3 ∧
    Tendsto (average M (radius x) q M) (𝓝[>] 0) (𝓝 (measured M q K x τ)) := by
  have hr : radius (line M x τ) = radius x := by simp [radius, line, observer]
  have hn : radius x ≠ 0 := by linarith [h.1, h.2.1]
  have hg : ∀ᶠ y in 𝓝 (line M x τ), 2*M < radius y :=
    (Lorentz.Vector.coordCLM R₁).continuous.continuousAt.eventually
      (lt_mem_nhds (show 2*M < radius (line M x τ) by rw [hr]; exact h.2.1))
  have hf : field (history K τ) (line M x τ) = Radial.radial (M / radius x ^ 3) := by
    rw [show M / radius x ^ 3 = (1 / radius x * M) / radius (line M x τ) ^ 2
        by rw [hr]; ring]
    apply local_field hχ (hr.trans_ne hn)
    filter_upwards [hg, he] with y hy hz
    intro j
    rw [hz.2 j, (hv.linet_unique h.1 hs hb hc hH hfar hy hz.1).1]
    simp [Radial.potential, neg_div]
  have ht (i j : Idx) : (∫ t in Iio τ, field (fun y => K y t) (line M x τ) i j) =
      Radial.radial (M / radius x ^ 3) i j := by rw [← history_field hd, hf]
  refine ⟨ht, ?_⟩
  rw [measured_eq q h hd, ht]
  simp only [Radial.radial, and_self, ite_true, reduceCtorEq, ite_false, sub_zero,
    ← mul_div_assoc]
  exact ⟨trivial, finite_part q M h.1 h.2.1⟩

end PhyslibElectromagnetism.Curved.SelfForce.Static
