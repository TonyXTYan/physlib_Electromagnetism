/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ScatteringMatrix

/-!
# Scattering states and uniqueness for two incident electromagnetic waves

Use positive real frequency, the exp(−iωt) convention and geometrised
units. A labels the incident wave from infinity, B the incident wave
from the past horizon, T the wave entering the future horizon and R
the wave returning to infinity. The boundary conditions specify
complex phases as well as powers. The mode time functions are not part
of radial uniqueness.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Interaction
open GeneralRelativity.Metrics.Spherical Multipole Scattering Filter Set Topology

/-- Complex boundary amplitudes supplied through the two real rotating
quadratures. -/
def ports (m n : Mode) (M ω : ℝ) (F : Filter ℝ) (I O : ℂ) : Prop :=
  traceAt m M ω F (realData I O) ∧ traceAt n M ω F (imagData I O)

/-- A pair of real radial solutions with both incident amplitudes and
both output amplitudes specified. -/
structure State (l : ℕ) (M ω : ℝ) (m n : Mode) (A B T R : ℂ) : Prop where
  /-- Real radial equation. -/
  re : solution l m M ω
  /-- Imaginary radial equation. -/
  im : solution l n M ω
  /-- The negative-phase wave goes into the horizon. -/
  horizon : ports m n M ω (𝓝[>] (2*M)) T B
  /-- The positive-phase wave escapes towards infinity. -/
  infinity : ports m n M ω atTop A R

variable {l : ℕ} {M ω : ℝ} {A B T R : ℂ} {m n : Mode} {F : Filter ℝ}

/-- Simultaneous inbound and outbound coefficients are equivalent to
the pair of real traces. -/
theorem ports_iff {x y : ℝ × ℝ} [F.NeBot] (a : traceAt m M ω F x)
    (b : traceAt n M ω F y) : ports m n M ω F A B ↔ A = inward x y ∧ B = outward x y := by
  constructor
  · intro h
    rw [tendsto_nhds_unique a h.1, tendsto_nhds_unique b h.2]
    exact ⟨(amplitudes A B).1.symm, (amplitudes A B).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    unfold ports
    rw [(quadratures x y).1, (quadratures x y).2]
    exact ⟨a, b⟩

namespace Frame
variable (P : Frame l M ω)

/-- The two incident waves determine the two outputs, for every
solution of the radial equations. -/
theorem ports_iff_outputs (hM : 0 < M) (hm : solution l m M ω) (hn : solution l n M ω)
    (h : ports m n M ω (𝓝[>] (2*M)) T B) :
    ports m n M ω atTop A R ↔ T = P.toHorizon A B ∧ R = P.toInfinity A B := by
  rw [ports_iff (P.at_infinity hM hm h.1) (P.at_infinity hM hn h.2),
    (P.transfer_waves _ _).1, (P.transfer_waves _ _).2,
    (amplitudes T B).1, (amplitudes T B).2, P.solve hM]

/-- Construct both real quadratures, with harmonic time factors
cos(ωt) and sin(ωt), for arbitrary incident waves. -/
theorem construct (hM : 0 < M) (hw : 0 < ω) (A B : ℂ) :
    ∃ p q : ℝ → ℝ × ℝ, State l M ω (mode M ω 0 p) (mode M ω (-Real.pi/2) q) A B
      (P.toHorizon A B) (P.toInfinity A B) := by
  obtain ⟨p, hp⟩ := trajectory_exists hM l ω (realData (P.toHorizon A B) B)
  obtain ⟨q, hq⟩ := trajectory_exists hM l ω (imagData (P.toHorizon A B) B)
  have a := hp.solves hM hw 0
  have b := hq.solves hM hw (-Real.pi/2)
  have h : ports (mode M ω 0 p) (mode M ω (-Real.pi/2) q) M ω (𝓝[>] (2*M))
      (P.toHorizon A B) B :=
    ⟨hp.horizon hM hw 0, hq.horizon hM hw (-Real.pi/2)⟩
  exact ⟨p, q, a, b, h, (P.ports_iff_outputs hM a b h).mpr ⟨rfl, rfl⟩⟩

end Frame

/-- Existence of a radial scattering state with arbitrary incoming
complex amplitudes and exact power conservation. -/
theorem state_exists (l : ℕ) (hM : 0 < M) (hw : 0 < ω) (A B : ℂ) :
    ∃ m n T R, State l M ω m n A B T R ∧
      Complex.normSq T + Complex.normSq R = Complex.normSq A + Complex.normSq B := by
  obtain ⟨P⟩ := frame_exists l hM hw
  obtain ⟨p, q, hs⟩ := P.construct hM hw A B
  exact ⟨_, _, _, _, hs, P.unitarity hM A B⟩

/-- Equality of the incident waves forces equality of the output
amplitudes and of both radial profiles throughout the exterior. -/
theorem State.unique (h : State l M ω m n A B T R) (hM : 0 < M) (hw : 0 < ω)
    {u v : Mode} {T' R' : ℂ} (g : State l M ω u v A B T' R') :
    T = T' ∧ R = R' ∧ EqOn m.R u.R (Ioi (2*M)) ∧ EqOn n.R v.R (Ioi (2*M)) := by
  obtain ⟨P⟩ := frame_exists l hM hw
  have a := (P.ports_iff_outputs hM h.re h.im h.horizon).mp h.infinity
  have b := (P.ports_iff_outputs hM g.re g.im g.horizon).mp g.infinity
  have e := a.1.trans b.1.symm
  subst T'
  exact ⟨rfl, a.2.trans b.2.symm, P.unique hM h.re g.re h.horizon.1 g.horizon.1,
    P.unique hM h.im g.im h.horizon.2 g.horizon.2⟩

/-- Every pair of real C² radial solutions admits a unique scattering
interpretation. No boundary expansion need be assumed. -/
theorem state_of_solution (hM : 0 < M) (hw : 0 < ω)
    (hm : solution l m M ω) (hn : solution l n M ω) :
    ∃ A B T R, State l M ω m n A B T R := by
  obtain ⟨P⟩ := frame_exists l hM hw
  obtain ⟨a,b⟩ := P.traces hM hm
  obtain ⟨c,d⟩ := P.traces hM hn
  exact ⟨_, _, _, _, hm, hn, (ports_iff a c).mpr ⟨rfl, rfl⟩,
    (ports_iff b d).mpr ⟨rfl, rfl⟩⟩

/-- At positive real frequency there is no nonzero solution with purely
outgoing boundary data at both ends. -/
theorem State.no_outgoing (h : State l M ω m n 0 0 T R) (hM : 0 < M) (hw : 0 < ω) :
    T = 0 ∧ R = 0 ∧ ∀ r, 2*M < r → m.R r = 0 ∧ n.R r = 0 := by
  obtain ⟨P⟩ := frame_exists l hM hw
  have a := (P.ports_iff_outputs hM h.re h.im h.horizon).mp h.infinity
  simp only [Frame.toHorizon, Frame.toInfinity, mul_zero, add_zero] at a
  have b := tendsto_nhds_unique (P.traces hM h.re).1 h.horizon.1
  have c := tendsto_nhds_unique (P.traces hM h.im).1 h.horizon.2
  refine ⟨a.1, a.2, fun r hr => ?_⟩
  rw [← recover_wave m M ω r, ← recover_wave n M ω r, P.expansion hM h.re hr,
    P.expansion hM h.im hr, b, c, a.1]
  simp [realData, imagData, combine, position]


/-- At every radius the existing power convention is the squared
modulus of the appropriate complex wave coefficient. -/
theorem local_power (m n : Mode) (M : ℝ) (hw : 0 < ω) (r : ℝ) :
    m.power n (schwarzschild M) ω (-1) r =
        Complex.normSq (inward (data m M ω r) (data n M ω r)) ∧
    m.power n (schwarzschild M) ω 1 r =
        Complex.normSq (outward (data m M ω r) (data n M ω r)) := by
  let s := Real.sin (phase M ω r)
  let c := Real.cos (phase M ω r)
  let a := m.R r
  let b := n.R r
  let d := m.momentum (schwarzschild M) r
  let e := n.momentum (schwarzschild M) r
  have h : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq _
  have f (k : ℝ) (hk : k = -1 ∨ k = 1) :
      ((ω*a + k*e)^2 + (ω*b - k*d)^2)/(4*ω^2) =
      ((a*c-d/ω*s + k*(b*s+e/ω*c))/2)^2 + ((b*c-e/ω*s - k*(a*s+d/ω*c))/2)^2 := by
    calc
      _ = (s^2+c^2) * ((a + k*(e/ω))^2 + (b - k*(d/ω))^2)/4 := by
        rw [h]
        field_simp
      _ = _ := by rcases hk with rfl | rfl <;> ring
  simp only [Mode.power, Complex.normSq_apply, inward, outward, data, coefficients]
  unfold s c a b d e at f
  constructor
  · convert f (-1) (Or.inl rfl) using 1; ring
  · convert f 1 (Or.inr rfl) using 1; ring

/-- Amplitude data give the corresponding power limits, with either
boundary filter. -/
theorem ports.powers (h : ports m n M ω F A B) (hw : 0 < ω) :
    Tendsto (m.power n (schwarzschild M) ω (-1)) F (𝓝 (Complex.normSq A)) ∧
    Tendsto (m.power n (schwarzschild M) ω 1) F (𝓝 (Complex.normSq B)) := by
  obtain ⟨a,b⟩ := h
  unfold traceAt at a b
  have c := a.prodMk_nhds b
  have i : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.normSq (inward z.1 z.2)) := by
    simp only [Complex.normSq_apply, inward]
    fun_prop
  have o : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      Complex.normSq (outward z.1 z.2)) := by
    simp only [Complex.normSq_apply, outward]
    fun_prop
  have hi := (i.tendsto _).comp c
  have ho := (o.tendsto _).comp c
  simp only [Function.comp_def, (amplitudes A B).1, (amplitudes A B).2] at hi ho
  exact ⟨hi.congr (fun r => (local_power m n M hw r).1.symm),
    ho.congr (fun r => (local_power m n M hw r).2.symm)⟩

/-- A unit incident wave from infinity gives nonzero transmission
through the horizon, strictly subunit reflection, and no outgoing
horizon power. The limiting values are proved from the solution. -/
theorem ingoing (l : ℕ) (hM : 0 < M) (hw : 0 < ω) :
    ∃ m n T R, State l M ω m n 1 0 T R ∧
      0 < Complex.normSq T ∧ Complex.normSq R < 1 ∧
      Complex.normSq T + Complex.normSq R = 1 ∧
      Tendsto (m.power n (schwarzschild M) ω (-1)) atTop (𝓝 1) ∧
      Tendsto (m.power n (schwarzschild M) ω 1) atTop (𝓝 (Complex.normSq R)) ∧
      Tendsto (m.power n (schwarzschild M) ω (-1)) (𝓝[>] (2*M)) (𝓝 (Complex.normSq T)) ∧
      Tendsto (m.power n (schwarzschild M) ω 1) (𝓝[>] (2*M)) (𝓝 0) := by
  obtain ⟨P⟩ := frame_exists l hM hw
  obtain ⟨p,q,h⟩ := P.construct hM hw 1 0
  have u := P.unitarity hM 1 0
  rw [map_zero, map_one, add_zero] at u
  have a : P.toHorizon 1 0 ≠ 0 := by
    simp [Frame.toHorizon, Frame.transmission, P.alpha_ne hM]
  have b := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp a))
  obtain ⟨i,j⟩ := h.infinity.powers hw
  obtain ⟨k,g⟩ := h.horizon.powers hw
  rw [map_one] at i
  rw [map_zero] at g
  exact ⟨_, _, _, _, h, b, by linarith only [u,b], u, i,j,k,g⟩

end PhyslibElectromagnetism.Curved.Interaction
