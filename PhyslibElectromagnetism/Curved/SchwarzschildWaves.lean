/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HarmonicWave
public import PhyslibElectromagnetism.Curved.ScatteringState

/-!
# Schwarzschild scattering as a Maxwell boundary-value problem

Take G = c = 1 and time factor exp(−iωt). The two-port state constructed
by radial evolution gives a real Maxwell potential on the regular open
exterior. In the one-sided problem the signed current is strictly
negative and a quantitative energy estimate bounds the transmitted
power below. No boundary data are imposed on a coordinate singularity.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Angular Filter Set Topology

variable {l : ℕ} {M ω : ℝ} {A B T R : ℂ} {m n : Mode}

/-- Every solution with the specified two-sided data conserves power. -/
theorem State.conservation (h : State l M ω m n A B T R) (hM : 0 < M) (hw : 0 < ω) :
    Complex.normSq T + Complex.normSq R = Complex.normSq A + Complex.normSq B := by
  obtain ⟨P⟩ := frame_exists l hM hw
  have a := (P.ports_iff_outputs hM h.re h.im h.horizon).mp h.infinity
  rw [a.1, a.2, P.unitarity hM]

private theorem limit {F : Filter ℝ} {K : ℝ} (h : ports m n M ω F A B)
    (hw : 0 < ω) (hp : Tendsto (fun r => Real.exp ((eigen l / ω) / r)) F (𝓝 K)) :
    Tendsto (fun r => envelope l m M ω r + envelope l n M ω r) F
      (𝓝 ((Complex.normSq B + Complex.normSq A) * (2*ω^2) * K)) := by
  have a := h.powers hw
  apply (((a.2.add a.1).mul_const (2*ω^2)).mul hp).congr
  intro r
  dsimp only [envelope]
  rw [power_sum, div_mul_cancel₀ _ (by positivity), add_mul]

/-- The radial energy envelope gives a frequency-dependent lower bound
on transmitted power for a wave incident only from infinity. -/
theorem State.transmission_bound (h : State l M ω m n 1 0 T R)
    (hM : 0 < M) (hw : 0 < ω) :
    2 / (1 + Real.exp ((eigen l / ω) / (2*M))) ≤ Complex.normSq T := by
  have he : ContinuousAt (fun r : ℝ => Real.exp ((eigen l / ω) / r)) (2*M) :=
    (continuousAt_const.div continuousAt_id (by positivity : 2*M ≠ 0)).rexp
  have a := limit (l := l) h.horizon hw (he.tendsto.mono_left nhdsWithin_le_nhds)
  have b := limit (l := l) (K := 1) h.infinity hw
    (by simpa using ((tendsto_const_nhds (x := eigen l / ω)).div_atTop tendsto_id).rexp)
  have hle : (Complex.normSq R + Complex.normSq 1) * (2*ω^2) * 1 ≤
      (Complex.normSq 0 + Complex.normSq T) * (2*ω^2) * Real.exp ((eigen l / ω) / (2*M)) := by
    apply le_of_tendsto b
    filter_upwards [eventually_gt_atTop (2*M)] with r hr
    apply ge_of_tendsto a
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with s hs hs'
    exact add_le_add (envelope_antitone hM hw h.re hs hr (le_of_lt hs'))
      (envelope_antitone hM hw h.im hs hr (le_of_lt hs'))
  have hc := h.conservation hM hw
  rw [map_zero, map_one, add_zero] at hc
  rw [map_zero, map_one, zero_add, mul_one, mul_right_comm (Complex.normSq T)] at hle
  have d := le_of_mul_le_mul_right hle (by positivity : 0 < 2*ω^2)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc, d]

/-- Strictly inward current for a unit incident wave. In particular,
both quadratures cannot vanish simultaneously at any finite radius. -/
theorem State.inward_current (h : State l M ω m n 1 0 T R)
    (hM : 0 < M) (hw : 0 < ω) {r : ℝ} (hr : 2*M < r) :
    m.current n (schwarzschild M) r < 0 ∧ (m.R r ≠ 0 ∨ n.R r ≠ 0) := by
  have a := area_trace (F := 𝓝[>] (2*M)) hM h.re h.im self_mem_nhdsWithin
    h.horizon.1 h.horizon.2 hr
  rw [area_eq, ← flux_identity, (amplitudes T 0).1, (amplitudes T 0).2, map_zero] at a
  have b : 0 < Complex.normSq T := lt_of_lt_of_le (by positivity) (h.transmission_bound hM hw)
  have d : m.current n (schwarzschild M) r < 0 := by
    have d : m.current n (schwarzschild M) r / ω < 0 := by rw [a]; linarith
    simpa only [zero_mul] using (div_lt_iff₀ hw).mp d
  refine ⟨d, ?_⟩
  by_cases e : m.R r = 0
  · right
    intro f
    simp [Mode.current, e, f] at d
  · exact Or.inl e

/-- Two-sided Maxwell scattering. The permitted input data are arbitrary
complex amplitudes at the two ends. The solution satisfies the full
real vacuum equations everywhere on the regular exterior. -/
theorem maxwell_scattering (l : ℕ) (hM : 0 < M) (hw : 0 < ω) (A B : ℂ) :
    ∃ m n T R, State l M ω m n A B T R ∧
      (∀ t, m.T t = Real.cos (ω*t) ∧ n.T t = Real.sin (ω*t)) ∧
      ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
        closed (field (superpose l m n)) x ∧
        ∀ j, divergence (flux Radial.weight (ginvComp (schwarzschild M))
          (field (superpose l m n))) x j = 0 := by
  obtain ⟨P⟩ := frame_exists l hM hw
  obtain ⟨p,q,h⟩ := P.construct hM hw A B
  refine ⟨_, _, _, _, h, fun t => ?_, fun x hr ha =>
    maxwell hM h.re h.im (harmonic M ω 0 p) (harmonic M ω (-Real.pi/2) q) hr ha⟩
  change Real.cos (ω*t + 0) = _ ∧ Real.cos (ω*t + -Real.pi/2) = _
  rw [add_zero, neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  exact ⟨rfl, rfl⟩


/-- Prescribing the two rotating coefficients at spatial infinity also
determines a real radial solution uniquely, without a condition at the
horizon. -/
theorem unique_at_infinity (hM : 0 < M) (hw : 0 < ω)
    (hm : solution l m M ω) (hn : solution l n M ω)
    {x : ℝ × ℝ} (a : traceAt m M ω atTop x) (b : traceAt n M ω atTop x) :
    EqOn m.R n.R (Ioi (2*M)) := by
  obtain ⟨P⟩ := frame_exists l hM hw
  have e (r : ℝ) (hr : 2*M < r) :
      area (data m M ω r) (data P.right M ω r) = area (data n M ω r) (data P.right M ω r) ∧
      area (data P.left M ω r) (data m M ω r) = area (data P.left M ω r) (data n M ω r) := by
    rw [area_trace hM hm P.second (eventually_gt_atTop _) a P.i₂ hr,
      area_trace hM hn P.second (eventually_gt_atTop _) b P.i₂ hr,
      area_trace hM P.first hm (eventually_gt_atTop _) P.i₁ a hr,
      area_trace hM P.first hn (eventually_gt_atTop _) P.i₁ b hr]
    exact ⟨rfl,rfl⟩
  have d := e (2*M+1) (by linarith)
  have h : P.coords m = P.coords n := Prod.ext d.1 d.2
  intro r hr
  rw [← recover_wave m M ω r, ← recover_wave n M ω r, P.expansion hM hm hr,
    P.expansion hM hn hr, h]

/-- The four complex amplitudes are intrinsic to the pair of real
radial profiles, including their phases. -/
theorem State.amplitudes_unique (h : State l M ω m n A B T R)
    {A' B' T' R' : ℂ} (g : State l M ω m n A' B' T' R') :
    A = A' ∧ B = B' ∧ T = T' ∧ R = R' := by
  have a := (ports_iff g.infinity.1 g.infinity.2).mp h.infinity
  have b := (ports_iff g.horizon.1 g.horizon.2).mp h.horizon
  rw [(amplitudes A' R').1, (amplitudes A' R').2] at a
  rw [(amplitudes T' B').1, (amplitudes T' B').2] at b
  exact ⟨a.1, b.2, b.1, a.2⟩


local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)

open SpaceTime in
private theorem electric {x : SpaceTime 3} (hm : solution l m M ω) (hn : solution l n M ω)
    (hr : 2*M < radius x) :
    field (superpose l m n) x t₀ φ₃ =
      (deriv m.T (x t₀) * m.R (radius x) + deriv n.T (x t₀) * n.R (radius x)) *
        profile l (polar x) := by
  have d {u : Mode} (hu : solution l u M ω) :
      DifferentiableAt ℝ (product u.T u.R (profile l)) x ∧
      ∂_ t₀ (product u.T u.R (profile l)) x =
        deriv u.T (x t₀) * u.R (radius x) * profile l (polar x) := by
    have dt := u.time.differentiable (by decide) (x t₀)
    have dr := (hu _ hr).1.differentiableAt (by decide)
    have dp := (profile_smooth l).differentiable (by decide) (polar x)
    have a : DifferentiableAt ℝ (fun y : SpaceTime 3 => u.T (y t₀)) x :=
      dt.comp x (differentiableAt_coord _ _)
    have b : DifferentiableAt ℝ (fun y : SpaceTime 3 => u.R (y r₁)) x :=
      dr.comp x (differentiableAt_coord _ _)
    have c : DifferentiableAt ℝ (fun y : SpaceTime 3 => profile l (y θ₂)) x :=
      dp.comp x (differentiableAt_coord _ _)
    refine ⟨(a.mul b).mul c, ?_⟩
    unfold product radius polar
    rw [deriv_mul_at t₀ (f := fun y : SpaceTime 3 => u.T (y t₀) * u.R (y r₁)) (a.mul b) c,
      deriv_mul_at t₀ a b, deriv_comp_coord _ _ t₀ x dt.hasDerivAt,
      deriv_comp_coord _ _ r₁ x dr.hasDerivAt, deriv_comp_coord _ _ θ₂ x dp.hasDerivAt]
    simp
  simp only [field, curl, superpose, potential, ite_true, reduceCtorEq, ite_false,
    deriv_const_at, deriv_add_at t₀ (d hm).1 (d hn).1, (d hm).2, (d hn).2]
  ring

/-- For every physical multipole and every exterior radius the unit
incident state has a nonzero electric field component somewhere on
the sphere during a cycle. This excludes a pure gauge solution. -/
theorem State.nonzero_field (h : State l M ω m n 1 0 T R) (hl : 0 < l)
    (hM : 0 < M) (hw : 0 < ω)
    (ht : ∀ t, m.T t = Real.cos (ω*t) ∧ n.T t = Real.sin (ω*t))
    {r : ℝ} (hr : 2*M < r) :
    ∃ x, radius x = r ∧ 0 < Real.sin (polar x) ∧ field (superpose l m n) x t₀ φ₃ ≠ 0 := by
  obtain ⟨θ,hθ,hπ,hf⟩ := Angular.nonzero hl
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have hp : profile l θ ≠ 0 := by rw [profile_eq]; exact mul_ne_zero hs.ne' hf.ne'
  have hm : m.T = fun t => Real.cos (ω*t) := funext fun t => (ht t).1
  have hn : n.T = fun t => Real.sin (ω*t) := funext fun t => (ht t).2
  have dt (t : ℝ) : HasDerivAt (fun t => ω*t) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have e : ∃ t, deriv m.T t * m.R r + deriv n.T t * n.R r ≠ 0 := by
    rw [hm, hn]
    rcases (h.inward_current hM hw hr).2 with a | b
    · let t := (Real.pi/2)/ω
      have eq : ω*t = Real.pi/2 := mul_div_cancel₀ _ hw.ne'
      refine ⟨t, ?_⟩
      rw [(dt t).cos.deriv, (dt t).sin.deriv, eq]
      simp [a, hw.ne']
    · refine ⟨0, ?_⟩
      rw [(dt 0).cos.deriv, (dt 0).sin.deriv]
      simp [b, hw.ne']
  obtain ⟨t, hne⟩ := e
  let x : SpaceTime 3 := ⟨Sum.elim (fun _ => t) ![r, θ, 0]⟩
  refine ⟨x, rfl, hs, ?_⟩
  rw [electric h.re h.im (show 2*M < radius x from hr)]
  exact mul_ne_zero hne hp


end PhyslibElectromagnetism.Curved.Interaction
