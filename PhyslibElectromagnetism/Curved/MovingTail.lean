/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MovingAxial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonzero history contribution at a moving particle

Work with finite source segments in one radiative multipole. The
radial derivative of the interior response vanishes at coincidence,
but its first coefficient in the source parameter separation is
proportional to the tortoise velocity times the barrier. This gives
a strict sign for short histories without estimating all earlier
interactions or assuming a value for the field on the worldline.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen.Worldline
open Filter Set MeasureTheory
open scoped Topology

variable {A B : ℝ ≃o ℝ} {M C τ i j : ℝ} {V m : ℝ → ℝ} {l : ℕ}

private theorem cont_event (A B : ℝ ≃o ℝ) (τ : ℝ) :
    Continuous (fun s => event A B τ (0,s)) := by
  have hu : Continuous (fun s => A τ - 0 - A s) := continuous_const.sub A.continuous
  have hv : Continuous (fun s => B τ + 0 - B s) := continuous_const.sub B.continuous
  exact ((B.continuous.sub A.continuous).div_const 2).prodMk
    (hu.prodMk hv)

private theorem average_limit (hv : Continuous V) (h : Bounded V C) (A B : ℝ ≃o ℝ) (τ : ℝ)
    {F : ℝ → ℝ → Point} (hc : Continuous F.uncurry)
    (he : ∀ t, F τ t = (position A B τ,0,0)) :
    Tendsto (fun s => ∫ t in (0 : ℝ)..1, density V (F s t)) (𝓝[<] τ)
      (𝓝 (-V (position A B τ)/4)) := by
  have hi : Continuous (fun s => ∫ t in (0 : ℝ)..1, density V (F s t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => density V (F s t)) ((density_continuous hv h).comp hc) _ _
  have hx : (∫ t in (0 : ℝ)..1, density V (F τ t)) = -V (position A B τ)/4 := by
    simp [he, density, coefficient, (edges hv h (position A B τ) 0).1]
  rw [← hx]
  exact hi.continuousAt.continuousWithinAt

/-- First nonzero coefficient of the moving radial history integrand.
It is proportional to the tortoise speed (j−i)/2. -/
theorem coincidence (hv : Continuous V) (h : Bounded V C) (hm : Continuous m)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) :
    Tendsto (fun s => gradient A B m V τ (0,s) / (τ-s)) (𝓝[<] τ)
      (𝓝 (m τ * (j-i) * V (position A B τ) / 8)) := by
  let u (s : ℝ) := A τ - A s
  let v (s : ℝ) := B τ - B s
  let H (s t : ℝ) : Point := (position A B s, u s, v s * t)
  let G (s t : ℝ) : Point := (position A B s, u s * t, v s)
  have ha : Continuous (fun z : ℝ × ℝ => position A B z.1) :=
    ((B.continuous.sub A.continuous).div_const 2).comp continuous_fst
  have hu : Continuous (fun z : ℝ × ℝ => u z.1) :=
    continuous_const.sub (A.continuous.comp continuous_fst)
  have hw : Continuous (fun z : ℝ × ℝ => v z.1) :=
    continuous_const.sub (B.continuous.comp continuous_fst)
  have hH := average_limit hv h A B τ (F := H)
    (ha.prodMk (hu.prodMk (hw.mul continuous_snd))) (by simp [H,u,v])
  have hG := average_limit hv h A B τ (F := G)
    (ha.prodMk ((hu.mul continuous_snd).prodMk hw)) (by simp [G,u,v])
  have ht : Tendsto m (𝓝[<] τ) (𝓝 (m τ)) := hm.continuousAt.continuousWithinAt
  have e := (ht.div_const 2).mul
    ((((hasDerivAt_iff_tendsto_slope_left_right.mp hB).1.mul hH).neg).add
      ((hasDerivAt_iff_tendsto_slope_left_right.mp hA).1.mul hG))
  rw [show m τ / 2 * (-(j * (-V (position A B τ) / 4)) + i * (-V (position A B τ) / 4)) =
      m τ * (j-i) * V (position A B τ) / 8 by ring] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : τ-s ≠ 0 := (sub_pos.mpr hs).ne'
  have hh : v s * (∫ t in (0:ℝ)..1, density V (H s t)) = du V (event A B τ (0,s)) := by
    simpa [H, du, event, u, v, smul_eq_mul] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => density V (position A B s,u s,t)) (v s)
  have hg : u s * (∫ t in (0:ℝ)..1, density V (G s t)) = dv V (event A B τ (0,s)) := by
    simpa [G, dv, event, u, v, smul_eq_mul] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => density V (position A B s,t,v s)) (u s)
  rw [gradient, ← hh, ← hg, slope_def_field, slope_def_field]
  rw [show s-τ = -(τ-s) by ring]
  unfold u v
  field_simp
  ring

/-- Strictly outward tortoise motion and positive source density
produce a positive direct-subtracted radial derivative for every
sufficiently short history in each Schwarzschild radiative degree. -/
theorem short_history (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hp : 0 < m τ)
    (hA : HasDerivAt A i τ) (hB : HasDerivAt B j τ) (hv : i < j) :
    ∃ s < τ, ∀ L ∈ Ioo s τ, 0 < recoil A B m (barrier M l) τ L := by
  have hc := barrier_continuous hM l
  have h := barrier_bound hM hl
  have he := coincidence hc h hm hA hB
  have ha : 0 < barrier M l (position A B τ) :=
    (Multipole.peak l hl hM (areal_spec hM _).1).1
  have ht := he.eventually (lt_mem_nhds
    (show 0 < m τ * (j-i) * barrier M l (position A B τ) / 8 from
      div_pos (mul_pos (mul_pos hp (sub_pos.mpr hv)) ha) (by norm_num)))
  obtain ⟨s, hs, hst⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := τ)).mp ht
  refine ⟨s,hs,?_⟩
  intro L hL
  obtain ⟨hu,hw⟩ := first_continuous hc h
  have hg : Continuous (fun t => gradient A B m (barrier M l) τ (0,t)) :=
    (hm.div_const 2).mul (((hu.comp (cont_event A B τ)).neg).add (hw.comp (cont_event A B τ)))
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _) ?_ hL.2
  intro t ht
  exact (div_pos_iff_of_pos_right (sub_pos.mpr ht.2)).mp (hst ⟨hL.1.trans ht.1,ht.2⟩)


/-- The axial dipole contribution to the measured radial covector
is strictly positive on sufficiently short segments for positive
charge, positive angular rate and positive radial tortoise speed,
away from the polar axes. This is a sector sign, before adding other
modes or accounting for a pre-existing field. -/
theorem outward_dipole (hM : 0 < M) (hA : HasDerivAt A i τ)
    (hB : HasDerivAt B j τ) (hi : 0 < i) (hv : i < j)
    {q : ℝ} (hq : 0 < q) {θ ω : ℝ → ℝ} (hθ : Continuous θ)
    (hω : Continuous ω) (ho : 0 < ω τ) (hs : 0 < Real.sin (θ τ))
    {x : SpaceTime 3} (hr : x (Sum.inr 0) = radiusAt A B M τ)
    (hp : x (Sum.inr 1) = θ τ) (u : Form) (hu : u (Sum.inr 2) = ω τ) :
    ∃ s < τ, ∀ L ∈ Ioo s τ,
      0 < q * Charged.contract u (field (slice A B (current q θ ω) M τ L 1) x (Sum.inr 0)) := by
  have hc : Continuous (current q θ ω) :=
    (continuous_const.mul hω).mul ((Angular.profile_smooth 1).continuous.comp hθ)
  have hq' : 0 < current q θ ω τ := by
    unfold current dipoleLoad
    rw [Angular.dipole]
    positivity
  obtain ⟨s,hs',he⟩ := short_history hM (by decide : 0 < 1) hc hq' hA hB hv
  refine ⟨s,hs',?_⟩
  intro L hL
  rw [dipole_force hM hL.2 hA hB hi (hi.trans hv) q hθ hω hr hp u hu]
  exact div_pos (mul_pos (mul_pos (mul_pos hq ho) (sq_pos_of_pos hs)) (he L hL))
    (Multipole.exterior_lapse hM (areal_spec hM _).1)

end PhyslibElectromagnetism.Curved.NullGreen.Worldline
