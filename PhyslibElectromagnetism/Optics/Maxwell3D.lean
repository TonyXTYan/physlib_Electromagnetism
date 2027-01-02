/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import PhyslibElectromagnetism.Fields.Poynting
public import PhyslibElectromagnetism.Optics.MaxwellSlab

/-!
# From three-dimensional Maxwell fields to a slab

Use real instantaneous E (V/m) and H (A/m) in a source-free, homogeneous
isotropic medium of permittivity ε (F/m) and permeability μ (H/m). Coordinates
are in metres, time in seconds and angular frequency ω in rad/s. A phasor
A + i B represents the real part of (A + i B) exp(−iωt).

The normal is the third Cartesian basis vector. We assume translation symmetry
parallel to the faces and single-frequency time dependence. The spatial fields
are differentiable extensions of the interior up to the faces. These hypotheses
allow both transverse polarisations and arbitrary superpositions of forward
and backward waves. The curl equations alone suffice for the reduction.

Pointwise laws inside the slab do not constrain jumps between media. For those
we use the integral curl laws across shrinking rectangular loops, with no sheet
current. For example, the model covers normal incidence from a lossless medium
onto a dielectric film surrounded on both sides by that medium.

For a vacuum region the final section obtains the differential equations
from Physlib’s four-potential extremality condition. Free-space smoothness
and a material interface are separate hypotheses. We do not extend a single
smooth potential through a jump in the constitutive coefficients.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Maxwell3D
open Space Set
local notation "Vec" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => Space 3 → Vec

/-- Real fields obey both Gauss laws, Faraday and Ampère–Maxwell at x for
all times. Time derivatives below will be witnessed by the harmonic ansatz. -/
def laws (ε μ : ℝ) (E H : ℝ → Field) (x : Space 3) : Prop :=
  ∀ t : ℝ, (∇ ⬝ E t) x = 0 ∧ (∇ ⬝ H t) x = 0 ∧
    (∇ ⨯ E t) x = (-μ) • _root_.deriv (fun s => H s x) t ∧
    (∇ ⨯ H t) x = ε • _root_.deriv (fun s => E s x) t

/-- Instantaneous field from its two real quadratures. -/
def instant (ω : ℝ) (A B : Field) (t : ℝ) (x : Space 3) : Vec :=
  Real.cos (ω * t) • A x + Real.sin (ω * t) • B x

private theorem velocity (ω : ℝ) (A B : Field) (x : Space 3) (t : ℝ) :
    _root_.deriv (fun s => instant ω A B s x) t =
      (-Real.sin (ω * t) * ω) • A x + (Real.cos (ω * t) * ω) • B x := by
  have d := (hasDerivAt_id' t).const_mul ω
  have v := ((d.cos.smul_const (A x)).add (d.sin.smul_const (B x))).deriv
  rw [mul_one] at v
  exact v

variable {ε μ ω L : ℝ} {A B C D : Field} {x : Space 3}

/-- Sample at zero and a quarter period to isolate the two quadratures of
each curl equation. This step uses neither a spatial ansatz nor polarisation. -/
theorem quadrature_curls (hω : ω ≠ 0)
    (h : laws ε μ (instant ω A B) (instant ω C D) x) :
    (∇ ⨯ A) x = (-μ * ω) • D x ∧ (∇ ⨯ B) x = (μ * ω) • C x ∧
    (∇ ⨯ C) x = (ε * ω) • B x ∧ (∇ ⨯ D) x = (-(ε * ω)) • A x := by
  let q := Real.pi / 2 / ω
  have hq : ω * q = Real.pi / 2 := mul_div_cancel₀ _ hω
  have f₀ (F G : Field) : instant ω F G 0 = F := by ext; simp [instant]
  have fq (F G : Field) : instant ω F G q = G := by ext; simp [instant, hq]
  have u := (h 0).2.2
  have v := (h q).2.2
  simp only [velocity, f₀, mul_zero, Real.sin_zero, Real.cos_zero, one_mul, neg_zero,
    zero_mul, zero_smul, zero_add, smul_smul] at u
  simp only [velocity, fq, hq, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_mul,
    one_mul, zero_mul, zero_smul, add_zero, smul_smul, mul_neg, neg_neg] at v
  exact ⟨u.1, v.1, u.2, v.2⟩

/-- The normal line on which the fields are sampled. -/
def normal (z : ℝ) : Space 3 := z • Space.basis 2

/-- Spatial regularity at x and invariance under both tangential translations. -/
def planar (F : Field) (x : Space 3) : Prop :=
  (∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x) ∧
  ∀ j : Fin 3, j ≠ 2 → ∀ s : ℝ, F (x + s • Space.basis j) = F x

private theorem parallel_zero (h : planar A x) (i j : Fin 3) (hj : j ≠ 2) :
    Space.deriv j (fun y => A y i) x = 0 := by
  have d : HasDerivAt (fun s : ℝ => x + s • Space.basis j) (Space.basis j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Space.basis j)).const_add x
  have hd := (h.1 i).hasFDerivAt
  have dx : (fun s : ℝ => x + s • Space.basis j) 0 = x := by simp
  rw [← dx] at hd
  have e := hd.comp_hasDerivAt 0 d
  have eq : (fun y => A y i) ∘ (fun s : ℝ => x + s • Space.basis j) =
      (fun _ : ℝ => A x i) := by ext s; simp [h.2 j hj]
  rw [eq, dx] at e
  exact e.unique (hasDerivAt_const _ _)

private theorem along_normal {z : ℝ} (h : planar A (normal z)) (i : Fin 3) :
    HasDerivAt (fun s => A (normal s) i)
      (Space.deriv 2 (fun y => A y i) (normal z)) z := by
  have d : HasDerivAt normal (Space.basis 2) z := by
    unfold normal
    simpa only [one_smul] using (hasDerivAt_id' z).smul_const (Space.basis 2)
  exact (h.1 i).hasFDerivAt.comp_hasDerivAt z d

private theorem tangential_x {z : ℝ} (h : planar A (normal z)) :
    HasDerivAt (fun s => A (normal s) 0) ((∇ ⨯ A) (normal z) 1) z := by
  change HasDerivAt _ (Space.deriv 2 (fun y => A y 0) (normal z) -
    Space.deriv 0 (fun y => A y 2) (normal z)) _
  rw [parallel_zero h 2 0 (by decide), sub_zero]
  exact along_normal h 0

private theorem tangential_y {z : ℝ} (h : planar A (normal z)) :
    HasDerivAt (fun s => A (normal s) 1) (-((∇ ⨯ A) (normal z) 0)) z := by
  change HasDerivAt _ (-(Space.deriv 1 (fun y => A y 2) (normal z) -
    Space.deriv 2 (fun y => A y 1) (normal z))) _
  rw [parallel_zero h 2 1 (by decide), zero_sub, neg_neg]
  exact along_normal h 1

private theorem longitudinal_zero {k : ℝ} (h : planar A x)
    (e : (∇ ⨯ A) x = k • B x) (hk : k ≠ 0) : B x 2 = 0 := by
  have hc : (∇ ⨯ A) x 2 = 0 := by
    change Space.deriv 0 (fun y => A y 1) x - Space.deriv 1 (fun y => A y 0) x = 0
    rw [parallel_zero h 1 0 (by decide), parallel_zero h 0 1 (by decide), sub_zero]
  rw [e] at hc
  exact (mul_eq_zero.mp (show k * B x 2 = 0 from hc)).resolve_left hk

/-- No longitudinal field is possible for a nonzero frequency and nonzero
material coefficients. In particular, transversality need not be postulated. -/
theorem transverse (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    (h : laws ε μ (instant ω A B) (instant ω C D) x)
    (a : planar A x) (b : planar B x) (c : planar C x) (d : planar D x) :
    A x 2 = 0 ∧ B x 2 = 0 ∧ C x 2 = 0 ∧ D x 2 = 0 := by
  obtain ⟨ea, eb, ec, ed⟩ := quadrature_curls hω h
  exact ⟨longitudinal_zero d ed (neg_ne_zero.mpr (mul_ne_zero hε hω)),
    longitudinal_zero c ec (mul_ne_zero hε hω),
    longitudinal_zero b eb (mul_ne_zero hμ hω),
    longitudinal_zero a ea (mul_ne_zero (neg_ne_zero.mpr hμ) hω)⟩

/-- Peak phasor of a Cartesian component on the normal line. -/
def phasor (A B : Field) (i : Fin 3) (z : ℝ) : ℂ :=
  (A (normal z) i : ℂ) + (B (normal z) i : ℂ) * Complex.I

open Complex

/-- Three-dimensional hypotheses on the normal line, including at the
endpoints for the interior extensions of the quadratures. -/
def slab (ε μ ω L : ℝ) (A B C D : Field) : Prop :=
  ∀ z ∈ Icc 0 L, laws ε μ (instant ω A B) (instant ω C D) (normal z) ∧
    planar A (normal z) ∧ planar B (normal z) ∧ planar C (normal z) ∧ planar D (normal z)

/-- The real Maxwell equations imply the scalar complex slab system for
the Eₓ, Hᵧ polarisation. -/
theorem slab_curls (hω : ω ≠ 0) (h : slab ε μ ω L A B C D) :
    MaxwellSlab.curls (phasor A B 0) (phasor C D 1) ε μ ω L := by
  intro z hz
  obtain ⟨hx, a, b, c, d⟩ := h z hz
  obtain ⟨ea, eb, ec, ed⟩ := quadrature_curls hω hx
  constructor
  · have g := (tangential_x a).ofReal_comp.add ((tangential_x b).ofReal_comp.mul_const I)
    rw [ea, eb] at g
    convert g using 1
    · rfl
    simp [phasor, PiLp.smul_apply, smul_eq_mul]
    ring_nf; simp [I_sq]; ring
  · have g := (tangential_y c).ofReal_comp.add ((tangential_y d).ofReal_comp.mul_const I)
    rw [ec, ed] at g
    convert g using 1
    · rfl
    simp [phasor, PiLp.smul_apply, smul_eq_mul]
    ring_nf; simp [I_sq]; ring

/-- The complementary polarisation uses the right-handed pair Eᵧ, −Hₓ. -/
theorem slab_curls_y (hω : ω ≠ 0) (h : slab ε μ ω L A B C D) :
    MaxwellSlab.curls (phasor A B 1) (fun z => -phasor C D 0 z) ε μ ω L := by
  intro z hz
  obtain ⟨hx, a, b, c, d⟩ := h z hz
  obtain ⟨ea, eb, ec, ed⟩ := quadrature_curls hω hx
  constructor
  · have g := (tangential_y a).ofReal_comp.add ((tangential_y b).ofReal_comp.mul_const I)
    rw [ea, eb] at g
    convert g using 1
    · rfl
    simp [phasor, PiLp.smul_apply, smul_eq_mul]
    ring_nf; simp [I_sq]
  · have g := ((tangential_x c).ofReal_comp.add ((tangential_x d).ofReal_comp.mul_const I)).neg
    rw [ec, ed] at g
    convert g using 1
    · rfl
    simp [phasor, PiLp.smul_apply, smul_eq_mul]
    ring_nf; simp [I_sq]; ring

open Filter MeasureTheory Topology

/-- Integral curl law across a rectangular loop of half-height h, per metre
of width, in one tangential polarisation. F and G are the left and right
fields in the same Cartesian basis. K is the ordinary bulk contribution
to circulation per unit height and J the signed sheet contribution. The
normal edges cancel by tangential translation symmetry. -/
def loopLaw (F G K : ℝ → ℂ) (z : ℝ) (J : ℂ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), IntervalIntegrable K volume (z-h) (z+h) ∧
    G (z+h) - F (z-h) = J + ∫ s in (z-h)..(z+h), K s

/-- A locally integrable bulk source cannot contribute to the jump. This
works even for an unbounded bulk source or a step in a material coefficient. -/
theorem sheet_jump {F G K : ℝ → ℂ} {z : ℝ} {J : ℂ}
    (f : ContinuousAt F z) (g : ContinuousAt G z) (h : loopLaw F G K z J) :
    G z - F z = J := by
  obtain ⟨a, ha, ha'⟩ := (h.and self_mem_nhdsWithin).exists
  have ha₀ : 0 < a := ha'
  have lo : z-a < z := sub_lt_self z ha₀
  have hi : z < z+a := lt_add_of_pos_right z ha₀
  have hc : ContinuousAt (fun b => ∫ s in z..b, K s) z := by
    have hz : z ∈ uIcc (z-a) (z+a) := by
      rw [uIcc_of_le (lo.trans hi).le]
      exact ⟨lo.le, hi.le⟩
    apply (intervalIntegral.continuousOn_primitive_interval' ha.1 hz z hz).continuousAt
    rw [uIcc_of_le (lo.trans hi).le]
    exact Icc_mem_nhds lo hi
  have hδ : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun s => z+s) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add hδ
  have hm : Tendsto (fun s => z-s) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub hδ
  have hi₀ : Tendsto (fun b => ∫ s in z..b, K s) (𝓝 z) (𝓝 0) := by
    simpa using hc.tendsto
  have rhs := tendsto_const_nhds (x := J) |>.add
    (((hi₀.comp hm).neg).add (hi₀.comp hp))
  simp only [neg_zero, add_zero] at rhs
  apply tendsto_nhds_unique_of_eventuallyEq ((g.tendsto.comp hp).sub (f.tendsto.comp hm)) rhs
  filter_upwards [h, self_mem_nhdsWithin] with b hb hb'
  have hb₀ : 0 < b := hb'
  have hz : z ∈ uIcc (z-b) (z+b) := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have add := intervalIntegral.integral_add_adjacent_intervals
    (hb.1.mono_set (uIcc_subset_uIcc_left hz)) (hb.1.mono_set (uIcc_subset_uIcc_right hz))
  simp only [Function.comp_apply, hb.2, ← add, intervalIntegral.integral_symm z (z-b)]

/-- Faraday and Ampère–Maxwell integral laws at the face z with the medium
(ε₁, μ₁) on the left, (ε₂, μ₂) on the right. The two integrands are iωBᵧ
and iωDₓ. Both sheet contributions vanish. -/
def interface (ε₁ μ₁ ε₂ μ₂ ω z : ℝ) (E₁ H₁ E₂ H₂ : ℝ → ℂ) : Prop :=
  loopLaw E₁ E₂ (fun s => I * ω *
    (if s ≤ z then μ₁ * H₁ s else μ₂ * H₂ s)) z 0 ∧
  loopLaw H₁ H₂ (fun s => I * ω *
    (if s ≤ z then ε₁ * E₁ s else ε₂ * E₂ s)) z 0

/-- With continuous extensions on each side, the two tangential traces
must match across a sheet-free interface. -/
theorem matching {ε₁ μ₁ ε₂ μ₂ z : ℝ} {E₁ H₁ E₂ H₂ : ℝ → ℂ}
    (h : interface ε₁ μ₁ ε₂ μ₂ ω z E₁ H₁ E₂ H₂)
    (a : ContinuousAt E₁ z) (b : ContinuousAt H₁ z)
    (c : ContinuousAt E₂ z) (d : ContinuousAt H₂ z) :
    E₂ z = E₁ z ∧ H₂ z = H₁ z :=
  ⟨sub_eq_zero.mp (sheet_jump a c h.1), sub_eq_zero.mp (sheet_jump b d h.2)⟩

/-- Airy reflection for a positive thickness, lossless film between equal
lossless exterior media. The exterior data are continuous extensions to
the respective faces with unit incoming characteristic amplitude on the
left and no incoming wave on the right. Thus Eₗ 0 − 1 is the reflected
electric amplitude. Neither interior propagation nor tangential matching
is assumed. The incident and reflected electric fields are both along x. -/
theorem reflection {ε₀ μ₀ : ℝ} {Eₗ Hₗ Eᵣ Hᵣ : ℝ → ℂ}
    (hε : 0 < ε) (hμ : 0 < μ) (hω : ω ≠ 0) (hL : 0 < L)
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (h : slab ε μ ω L A B C D)
    (hl : interface ε₀ μ₀ ε μ ω 0 Eₗ Hₗ (phasor A B 0) (phasor C D 1))
    (hr : interface ε μ ε₀ μ₀ ω L (phasor A B 0) (phasor C D 1) Eᵣ Hᵣ)
    (el : ContinuousAt Eₗ 0) (ml : ContinuousAt Hₗ 0)
    (er : ContinuousAt Eᵣ L) (mr : ContinuousAt Hᵣ L)
    (incident : Hₗ 0 + Real.sqrt (ε₀/μ₀) * Eₗ 0 = 2 * (Real.sqrt (ε₀/μ₀) : ℂ))
    (outgoing : Hᵣ L - Real.sqrt (ε₀/μ₀) * Eᵣ L = 0) :
    let y := Real.sqrt (ε₀/μ₀)
    let Y := Real.sqrt (ε/μ)
    let a : ℂ := ↑((y-Y)/(y+Y))
    let p := exp (I*ω*μ*Y*L)
    Eₗ 0 - 1 = (a-a*p^2)/(1-a*a*p^2) := by
  have hc := slab_curls hω h
  obtain ⟨e₀, m₀⟩ := hc 0 (left_mem_Icc.mpr hL.le)
  obtain ⟨eL, mL⟩ := hc L (right_mem_Icc.mpr hL.le)
  obtain ⟨le₀, lm₀⟩ := matching hl el ml e₀.continuousAt m₀.continuousAt
  obtain ⟨reL, rmL⟩ := matching hr eL.continuousAt mL.continuousAt er mr
  apply MaxwellSlab.reflection _ _ ε μ ω L (Real.sqrt (ε₀/μ₀)) hε hμ hL.le
    (by positivity) hc (Eₗ 0 - 1) (Eᵣ L)
  · rw [le₀]
    ring
  · rw [lm₀]
    linear_combination incident
  · exact reL.symm
  · rw [← rmL]
    exact sub_eq_zero.mp outgoing

section Vacuum

open Electromagnetism ElectromagneticPotential ContDiff

/-- Maxwell equations with volume sources ρ (C/m³) and J (A/m²), including
witnesses to differentiability in time. This formulation allows a later
specialisation to a region without sources. -/
def sourced (ε μ : ℝ) (E H : ℝ → Field) (ρ : ℝ → Space 3 → ℝ)
    (J : ℝ → Field) (x : Space 3) : Prop :=
  ∀ t : ℝ, ∃ Et Ht : Vec, HasDerivAt (fun s => E s x) Et t ∧
    HasDerivAt (fun s => H s x) Ht t ∧
    (∇ ⬝ E t) x = ρ t x / ε ∧ (∇ ⬝ H t) x = 0 ∧
    (∇ ⨯ E t) x = (-μ) • Ht ∧ (∇ ⨯ H t) x = J t x + ε • Et

/-- In a region without charge or current the sourced equations give the
four equations used by the optical reduction. -/
theorem sourced.to_laws {E H J : ℝ → Field} {ρ : ℝ → Space 3 → ℝ}
    (h : sourced ε μ E H ρ J x)
    (hρ : ∀ t, ρ t x = 0) (hJ : ∀ t, J t x = 0) :
    laws ε μ E H x := by
  intro t
  obtain ⟨Et, Ht, dE, dH, ge, gm, f, a⟩ := h t
  rw [hρ, zero_div] at ge
  rw [hJ, zero_add] at a
  rw [dE.deriv, dH.deriv]
  exact ⟨ge, gm, f, a⟩

open Matrix

/-- A sourced Maxwell solution obeys the local energy law when the two
spatial slices are differentiable. Positive E · J in W/m³ transfers power
from the field to matter. -/
theorem sourced.energy {E H J : ℝ → Field} {ρ : ℝ → Space 3 → ℝ}
    (h : sourced ε μ E H ρ J x) (t : ℝ)
    (hE : Differentiable ℝ (E t)) (hH : Differentiable ℝ (H t)) :
    HasDerivAt (fun s => Poynting.density ε μ (E s x) (H s x))
      (-(∇ ⬝ (fun y => E t y ⨯ₑ₃ H t y)) x - inner ℝ (E t x) (J t x)) t := by
  obtain ⟨_, _, dE, dH, _, _, f, a⟩ := h t
  exact Poynting.local_balance hE hH dE dH f a

private theorem magnetic_smooth {𝓕 : FreeSpace} {V : ElectromagneticPotential 3}
    (hV : ContDiff ℝ 2 V) (τ : Time) : Differentiable ℝ (V.magneticField 𝓕.c τ) := by
  rw [magneticField_eq_magneticFieldMatrix _ (hV.differentiable (by simp))]
  refine differentiable_euclidean.mpr fun i => ?_
  exact ((magneticFieldMatrix_space_contDiff (c := 𝓕.c) V (n := 1) hV τ
    (i+1, i+2)).differentiable one_ne_zero).neg

/-- In free space the equations with sources follow from Physlib's smooth
four-potential extremality condition. We identify time in seconds via
`Time.toRealCLE` and take H = B / μ₀. No assertion about the response of a
material to the field is needed for this vacuum result. -/
theorem sourced_of_extremum {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (x : Space 3) :
    sourced 𝓕.ε₀ 𝓕.μ₀
      (fun t => V.electricField 𝓕.c (Time.toRealCLE.symm t))
      (fun t => 𝓕.μ₀⁻¹ • V.magneticField 𝓕.c (Time.toRealCLE.symm t))
      (fun t => J.chargeDensity 𝓕.c (Time.toRealCLE.symm t))
      (fun t => J.currentDensity 𝓕.c (Time.toRealCLE.symm t)) x := by
  intro t
  let τ := Time.toRealCLE.symm t
  have hV₂ : ContDiff ℝ 2 V := hV.of_le ENat.LEInfty.out
  have db := magnetic_smooth (𝓕 := 𝓕) hV₂ τ
  have de := Time.hasDerivAt_comp_toRealCLE_symm (fun s => V.electricField 𝓕.c s x) t
    (electricField_differentiable_time hV₂ x τ)
  have dt : Differentiable ℝ (fun s => V.magneticField 𝓕.c s x) := by
    rw [magneticField_eq_magneticFieldMatrix _ (hV₂.differentiable (by simp))]
    refine differentiable_euclidean.mpr fun i => ?_
    exact ((magneticFieldMatrix_differentiable (c := 𝓕.c) V hV₂ (i+1, i+2)).comp
      (f := fun t : Time => (t, x)) (differentiable_id.prodMk (differentiable_const x))).neg
  have dh := (Time.hasDerivAt_comp_toRealCLE_symm (fun s => V.magneticField 𝓕.c s x) t
    (dt τ)).const_smul 𝓕.μ₀⁻¹
  refine ⟨_, _, de, dh, ThreeDimension.gaussLawElectric V J τ x h hV hJ, ?_, ?_, ?_⟩
  · rw [Space.div_smul _ _ db, Pi.smul_apply,
      ThreeDimension.gaussLawMagnetic V τ x hV, smul_zero]
  · rw [ThreeDimension.faradayLaw V τ x hV, neg_smul,
      smul_inv_smul₀ 𝓕.μ₀_ne_zero]
  · rw [Space.curl_smul _ _ db, Pi.smul_apply, ThreeDimension.ampereLaw V J τ x h hV hJ,
      smul_add, inv_smul_smul₀ 𝓕.μ₀_ne_zero, inv_smul_smul₀ 𝓕.μ₀_ne_zero]

variable {ν : ℝ}

private theorem smooth_quadratures (hν : ν ≠ 0)
    (h : ∀ t : ℝ, Differentiable ℝ (instant ν A B t)) :
    Differentiable ℝ A ∧ Differentiable ℝ B := by
  have ha : instant ν A B 0 = A := by ext; simp [instant]
  have hb : instant ν A B (Real.pi / 2 / ν) = B := by
    ext
    simp [instant, mul_div_cancel₀ _ hν]
  exact ⟨ha ▸ h 0, hb ▸ h (Real.pi / 2 / ν)⟩

/-- A smooth vacuum extremum with planar harmonic fields and vanishing
sources on the normal line supplies all the hypotheses of the slab
reduction. The two time-dependent equalities specify the frequency and
the four quadratures, without prescribing any normal dependence. -/
theorem slab_of_extremum {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (hν : ν ≠ 0)
    (hf : ∀ (t : Time) z, z ∈ Icc 0 L →
      J.chargeDensity 𝓕.c t (normal z) = 0 ∧ J.currentDensity 𝓕.c t (normal z) = 0)
    (he : (fun t => V.electricField 𝓕.c (Time.toRealCLE.symm t)) = instant ν A B)
    (hm : (fun t => 𝓕.μ₀⁻¹ • V.magneticField 𝓕.c (Time.toRealCLE.symm t)) = instant ν C D)
    (hs : ∀ F ∈ ({A, B, C, D} : Set (Field)), ∀ (x : Space 3) (j : Fin 3), j ≠ 2 →
      ∀ s : ℝ, F (x + s • Space.basis j) = F x) :
    slab 𝓕.ε₀ 𝓕.μ₀ ν L A B C D := by
  have hV₂ : ContDiff ℝ 2 V := hV.of_le ENat.LEInfty.out
  have ⟨da, db⟩ := smooth_quadratures (A := A) (B := B) hν (by
    rw [← he]
    intro t
    refine differentiable_euclidean.mpr fun i => ?_
    exact (electricField_apply_contDiff_space (n := 1) (i := i) (c := 𝓕.c) hV₂
      (Time.toRealCLE.symm t)).differentiable one_ne_zero)
  have ⟨dc, dd⟩ := smooth_quadratures (A := C) (B := D) hν (by
    rw [← hm]
    intro t
    exact (magnetic_smooth (𝓕 := 𝓕) hV₂ (Time.toRealCLE.symm t)).const_smul 𝓕.μ₀⁻¹)
  intro z hz
  have hp (F : Field) (d : Differentiable ℝ F) (m : F ∈ ({A, B, C, D} : Set (Field))) :
      planar F (normal z) :=
    ⟨fun i => (differentiable_euclidean.mp d i).differentiableAt, hs F m _⟩
  refine ⟨?_, hp A da (by simp), hp B db (by simp), hp C dc (by simp), hp D dd (by simp)⟩
  rw [← he, ← hm]
  exact (sourced_of_extremum V J h hV hJ (normal z)).to_laws
    (fun t => (hf (Time.toRealCLE.symm t) z hz).1)
    (fun t => (hf (Time.toRealCLE.symm t) z hz).2)

end Vacuum

end PhyslibElectromagnetism.Maxwell3D
