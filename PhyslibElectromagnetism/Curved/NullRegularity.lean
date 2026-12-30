/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SchwarzschildGreen
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint regularity of the null wave amplitude

Fix the source position. Integrating along the two characteristic
directions turns continuity of the first partials into a Fréchet
derivative. For a C¹ potential the integral expressions for those
partials then give C² regularity. This supplies the differentiability
needed for the four-dimensional Maxwell field in the cone interior.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.NullGreen
open Filter Set MeasureTheory Asymptotics GeneralRelativity.Metrics.Spherical
open scoped Topology

variable {V : ℝ → ℝ} {C M : ℝ}

private theorem product {A : ℝ × ℝ → ℝ} (ha : Continuous A) (x : ℝ × ℝ)
    (L : ℝ × ℝ →L[ℝ] ℝ) :
    HasFDerivAt (fun y => A y * (L y - L x)) (A x • L) x := by
  have he : Tendsto (fun y => A y - A x) (𝓝 x) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr ha.continuousAt
  have e := ((isLittleO_one_iff ℝ).mpr he).smul_isBigO
    (L.isBigO_comp (fun y => y-x) (𝓝 x))
  rw [hasFDerivAt_iff_isLittleO]
  simp only [one_smul, smul_eq_mul, map_sub] at e
  refine e.congr (fun y => ?_) (fun _ => rfl)
  simp [map_sub]
  ring

private def gradient (V : ℝ → ℝ) (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  du V (a,x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    dv V (a,x) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem riemann_d (hv : Continuous V) (h : Bounded V C) (a : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y => riemann V (a,y)) (gradient V a x) x := by
  let A (y : ℝ × ℝ) :=
    ∫ s in (0:ℝ)..1, du V (a,x.1+(y.1-x.1)*s,y.2)
  let B (y : ℝ × ℝ) :=
    ∫ t in (0:ℝ)..1, dv V (a,x.1,x.2+(y.2-x.2)*t)
  obtain ⟨hu,hw⟩ := first_continuous hv h
  have ha : Continuous A := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : ℝ × ℝ) s => du V (a,x.1+(y.1-x.1)*s,y.2))
    exact hu.comp (continuous_const.prodMk
      ((continuous_const.add ((continuous_fst.fst.sub continuous_const).mul
        continuous_snd)).prodMk continuous_fst.snd))
  have hb : Continuous B := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : ℝ × ℝ) t => dv V (a,x.1,x.2+(y.2-x.2)*t))
    exact hw.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.add ((continuous_fst.snd.sub continuous_const).mul continuous_snd))))
  have hd := ((product ha x (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (product hb x (ContinuousLinearMap.snd ℝ ℝ ℝ))).add_const (riemann V (a,x))
  rw [show A x = du V (a,x) by simp [A], show B x = dv V (a,x) by simp [B]] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  have h₁ : A y * (y.1-x.1) = riemann V (a,y) - riemann V (a,x.1,y.2) := by
    have hc : Continuous (fun s => du V (a,s,y.2)) :=
      hu.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have e := intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun s => du V (a,s,y.2)) (y.1-x.1) x.1
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at e
    rw [mul_comm, show (y.1-x.1)*A y = ∫ s in x.1..y.1, du V (a,s,y.2) by
      simpa [A] using e, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (first hv h a s y.2).1) (hc.intervalIntegrable _ _)]
  have h₂ : B y * (y.2-x.2) = riemann V (a,x.1,y.2) - riemann V (a,x) := by
    have hc : Continuous (fun t => dv V (a,x.1,t)) :=
      hw.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have e := intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun t => dv V (a,x.1,t)) (y.2-x.2) x.2
    rw [mul_comm, show (y.2-x.2)*B y = ∫ t in x.2..y.2, dv V (a,x.1,t) by
      simpa [B, smul_eq_mul] using e, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (first hv h a x.1 t).2) (hc.intervalIntegrable _ _)]
  change riemann V (a,y) = A y * (y.1-x.1) + B y * (y.2-x.2) + riemann V (a,x)
  rw [h₁,h₂]
  ring

private theorem c1 (hv : Continuous V) (h : Bounded V C) (a : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => riemann V (a,x)) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (riemann_d hv h a x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun x : ℝ × ℝ => riemann V (a,x)) = gradient V a from
    funext fun x => (riemann_d hv h a x).fderiv]
  obtain ⟨hu,hw⟩ := first_continuous hv h
  exact ((hu.comp (continuous_const.prodMk continuous_id)).smul continuous_const).add
    ((hw.comp (continuous_const.prodMk continuous_id)).smul continuous_const)


/-- For a continuously differentiable barrier both characteristic
derivatives have continuous first Fréchet derivatives. -/
theorem gradient_c1 (hv : ContDiff ℝ 1 V) (h : Bounded V C) (a : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => du V (a,x)) ∧
    ContDiff ℝ 1 (fun x : ℝ × ℝ => dv V (a,x)) := by
  have hd : ContDiff ℝ 1 (fun x : ℝ × ℝ => density V (a,x)) :=
    (((hv.comp (contDiff_const.add ((contDiff_snd.sub contDiff_fst).div_const 2))).neg).div_const 4).mul
      (c1 hv.continuous h a)
  constructor
  · have hc : ContDiff ℝ 1 (fun y : (ℝ × ℝ) × ℝ => density V (a,y.1.1,y.1.2*y.2)) :=
      hd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
    have he : (fun x : ℝ × ℝ => du V (a,x)) = fun x : ℝ × ℝ =>
        x.2 * ∫ t in (0:ℝ)..1, density V (a,x.1,x.2*t) := by
      funext x
      simpa [du, smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => density V (a,x.1,t)) x.2).symm
    rw [he]
    exact contDiff_snd.mul (hc.parametric_intervalIntegral (n := 1))
  · have hc : ContDiff ℝ 1 (fun y : (ℝ × ℝ) × ℝ => density V (a,y.1.1*y.2,y.1.2)) :=
      hd.comp (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst))
    have he : (fun x : ℝ × ℝ => dv V (a,x)) = fun x : ℝ × ℝ =>
        x.1 * ∫ t in (0:ℝ)..1, density V (a,x.1*t,x.2) := by
      funext x
      simpa [dv, smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun s => density V (a,s,x.2)) x.1).symm
    rw [he]
    exact contDiff_fst.mul (hc.parametric_intervalIntegral (n := 1))

/-- The fixed-source amplitude is C² jointly in both observation
coordinates, including across the two edges before causal truncation. -/
theorem riemann_c2 (hv : ContDiff ℝ 1 V) (h : Bounded V C) (a : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ × ℝ => riemann V (a,x)) := by
  refine (contDiff_succ_iff_fderiv (n := 1)).mpr
    ⟨fun x => (riemann_d hv.continuous h a x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x : ℝ × ℝ => riemann V (a,x)) = gradient V a from
    funext fun x => (riemann_d hv.continuous h a x).fderiv]
  obtain ⟨hu,hw⟩ := gradient_c1 hv h a
  exact (hu.smul contDiff_const).add (hw.smul contDiff_const)

/-- The Schwarzschild areal radius is C¹ along the whole tortoise line. -/
theorem areal_c1 (hM : 0 < M) : ContDiff ℝ 1 (areal M) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (areal_deriv hM x).differentiableAt, ?_⟩
  rw [show deriv (areal M) = fun x => 1 - 2*M/areal M x from
    funext fun x => (areal_deriv hM x).deriv]
  exact continuous_const.sub (continuous_const.div (areal_lipschitz hM).continuous
    (fun x => by linarith [(areal_spec hM x).1]))

/-- The Schwarzschild spin-one potential meets the C¹ requirement. -/
theorem barrier_c1 (hM : 0 < M) (l : ℕ) : ContDiff ℝ 1 (barrier M l) := by
  have hn (x : ℝ) : areal M x ≠ 0 := by linarith [(areal_spec hM x).1]
  have hr := areal_c1 hM
  exact (contDiff_const.mul
    (contDiff_const.sub (contDiff_const.div hr hn))).div (hr.pow 2) (fun x => pow_ne_zero 2 (hn x))

end PhyslibElectromagnetism.Curved.NullGreen
