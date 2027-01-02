/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Multipole
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scattering powers from interior Maxwell data

For any axial degree on the Schwarzschild exterior and real ω > 0,
the free-wave energy of each real radial solution has an integrating
factor that makes it decrease outwards. This gives finite incoming and
outgoing power limits at infinity without imposing them. The Wronskian
transports their difference to the horizon.

The boundary condition of zero outward power at the horizon remains
an input. No radial solution or normalisation is postulated at infinity.
The theorem is conditional on a pair of interior solutions. Quadratures
are combined as m.R + i n.R, with time convention exp(−iωt).
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Multipole
open GeneralRelativity.Metrics.Spherical Scattering Angular Filter Topology Set

/-- Free-wave energy of one real radial profile, using tortoise momentum.
The centrifugal contribution is excluded. -/
def energy (m : Mode) (M ω r : ℝ) : ℝ :=
  (ω * m.R r)^2 + (m.momentum (schwarzschild M) r)^2

variable {l : ℕ} {m n : Mode} {M ω r : ℝ}

/-- The derivative is integrable at infinity once the energy is bounded.
There is no singular lapse factor in this coordinate-radius derivative. -/
theorem energy_deriv (hM : 0 < M) (h : solution l m M ω) (hr : 2*M < r) :
    HasDerivAt (energy m M ω) (2 * eigen l / r^2 * m.R r *
      m.momentum (schwarzschild M) r) r := by
  have d := ((h r hr).1.differentiableAt (by decide)).hasDerivAt
  have p := (h.momentum_diff hM hr).hasDerivAt
  apply (((d.const_mul ω).fun_pow 2).add (p.fun_pow 2)).congr_deriv
  have eq := (h r hr).2
  unfold radial at eq
  apply mul_left_cancel₀ (exterior_lapse hM hr).ne'
  rw [show m.momentum (schwarzschild M) r =
    (schwarzschild M).metricFn r * deriv m.R r from rfl]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (2 * (schwarzschild M).metricFn r * deriv m.R r) * eq

/-- A monotone radial envelope, finite on each compact exterior interval. -/
def envelope (l : ℕ) (m : Mode) (M ω r : ℝ) : ℝ :=
  energy m M ω r * Real.exp ((eigen l / ω) / r)

private theorem envelope_deriv (hM : 0 < M) (hw : 0 < ω)
    (h : solution l m M ω) (hr : 2*M < r) :
    HasDerivAt (envelope l m M ω)
      (-(eigen l / (ω * r^2)) * (ω * m.R r - m.momentum (schwarzschild M) r)^2 *
        Real.exp ((eigen l / ω) / r)) r := by
  have rr : 0 < r := by linarith
  have e := ((hasDerivAt_const r (eigen l / ω)).div (hasDerivAt_id' r) rr.ne').exp
  apply ((energy_deriv hM h hr).mul e).congr_deriv
  unfold energy
  simp only [Pi.div_apply]
  field_simp
  ring

/-- The outgoing integrating factor removes a nonnegative square. -/
theorem envelope_antitone (hM : 0 < M) (hw : 0 < ω) (h : solution l m M ω) :
    AntitoneOn (envelope l m M ω) (Ioi (2*M)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ hr => (envelope_deriv hM hw h hr).continuousAt.continuousWithinAt
  · exact fun _ hr =>
      (envelope_deriv hM hw h (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [(envelope_deriv hM hw h (interior_subset hr)).deriv]
    simp only [neg_mul, neg_nonpos, eigen]
    positivity

/-- Finite limiting energy at infinity for every exterior real solution.
No amplitude limit is required for the oscillatory profile itself. -/
theorem energy_limit (hM : 0 < M) (hw : 0 < ω) (h : solution l m M ω) :
    ∃ q, Tendsto (energy m M ω) atTop (𝓝 q) := by
  let f := envelope l m M ω
  let X := f '' Ioi (2*M)
  have hx : X.Nonempty := (nonempty_Ioi : (Ioi (2*M)).Nonempty).image f
  have hb : BddBelow X := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    unfold f envelope energy
    positivity
  have hl : Tendsto f atTop (𝓝 (sInf X)) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
    · filter_upwards [eventually_gt_atTop (2*M)] with r hr
      exact ha.trans_le (csInf_le hb ⟨r, hr, rfl⟩)
    · obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := exists_lt_of_csInf_lt hx hb'
      filter_upwards [eventually_ge_atTop r] with t ht
      exact lt_of_le_of_lt (envelope_antitone hM hw h hr (lt_of_lt_of_le hr ht) ht) he
  have he : Tendsto (fun r : ℝ => Real.exp ((eigen l / ω) / r)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := eigen l / ω)).div_atTop tendsto_id).rexp
  refine ⟨sInf X, ?_⟩
  have t := hl.div he one_ne_zero
  rw [div_one] at t
  apply t.congr
  intro r
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-- Outward and inward powers add to the two free energies with a
common positive normalisation. -/
theorem power_sum (m n : Mode) (M ω r : ℝ) :
    m.power n (schwarzschild M) ω 1 r + m.power n (schwarzschild M) ω (-1) r =
      (energy m M ω r + energy n M ω r) / (2 * ω^2) := by
  unfold Mode.power energy
  by_cases h : ω = 0
  · simp [h]
  field_simp
  ring

/-- Existence of the power limits at infinity from the radial system.
The power difference is constant throughout the exterior. -/
theorem infinity (hM : 0 < M) (hw : 0 < ω)
    (hm : solution l m M ω) (hn : solution l n M ω) :
    ∃ I R, Tendsto (m.power n (schwarzschild M) ω (-1)) atTop (𝓝 I) ∧
      Tendsto (m.power n (schwarzschild M) ω 1) atTop (𝓝 R) ∧
      ∀ r, 2*M < r →
        m.power n (schwarzschild M) ω 1 r - m.power n (schwarzschild M) ω (-1) r = R-I := by
  obtain ⟨u, hu⟩ := energy_limit hM hw hm
  obtain ⟨v, hv⟩ := energy_limit hM hw hn
  let C := m.current n (schwarzschild M) (2*M+1) / ω
  have d (r : ℝ) (hr : 2*M < r) :
      m.power n (schwarzschild M) ω 1 r - m.power n (schwarzschild M) ω (-1) r = C := by
    rw [Mode.power_difference m n _ hw, current_const hM hm hn hr (show 2*M < 2*M+1 by linarith)]
  have h := (hu.add hv).div_const (2 * ω^2)
  refine ⟨_, _, ((h.sub_const C).div_const 2).congr' ?_,
    ((h.add_const C).div_const 2).congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (2*M)] with r hr
    linarith only [power_sum m n M ω r, d r hr]
  · filter_upwards [eventually_gt_atTop (2*M)] with r hr
    linarith only [power_sum m n M ω r, d r hr]
  · intro r hr
    rw [d r hr]
    ring

private theorem strict_absorption (hM : 0 < M) (hw : 0 < ω)
    (hm : solution l m M ω) (hn : solution l n M ω)
    (ho : Tendsto (m.power n (schwarzschild M) ω 1) (𝓝[>] (2*M)) (𝓝 0))
    {T : ℝ} (hi : Tendsto (m.power n (schwarzschild M) ω (-1)) (𝓝[>] (2*M)) (𝓝 T))
    (hr : 2*M < r) (hne : 0 < energy m M ω r + energy n M ω r) : 0 < T := by
  have e : ContinuousAt (fun s : ℝ => Real.exp ((eigen l / ω) / s)) (2*M) :=
    (continuousAt_const.div continuousAt_id (by positivity : 2*M ≠ 0)).rexp
  have h : Tendsto (fun s => envelope l m M ω s + envelope l n M ω s)
      (𝓝[>] (2*M)) (𝓝 (T * (2*ω^2) * Real.exp ((eigen l / ω) / (2*M)))) := by
    have t := ((ho.add hi).mul_const (2*ω^2)).mul (e.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_add] at t
    apply t.congr'
    filter_upwards with s
    dsimp only [envelope]
    rw [power_sum, div_mul_cancel₀ _ (by positivity), add_mul]
  have hle : envelope l m M ω r + envelope l n M ω r ≤
      T * (2*ω^2) * Real.exp ((eigen l / ω) / (2*M)) := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with y hy hy'
    exact add_le_add (envelope_antitone hM hw hm hy hr (le_of_lt hy'))
      (envelope_antitone hM hw hn hy hr (le_of_lt hy'))
  have hp : 0 < envelope l m M ω r + envelope l n M ω r := by
    rw [envelope, envelope, ← add_mul]
    exact mul_pos hne (Real.exp_pos _)
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (hp.trans_le hle) (Real.exp_pos _).le)
    (by positivity)

/-- No incident, reflected or transmitted amplitude limit needs to be
supplied. Given non-node Maxwell samples and vanishing outward power at
the horizon, the incident and reflected powers I and R exist at infinity.
The horizon absorbs I − R, strictly positive for a nontrivial profile. -/
theorem from_maxwell (hM : 0 < M) (hw : 0 < ω)
    (hm : samples l m M ω) (hn : samples l n M ω)
    (ho : Tendsto (m.power n (schwarzschild M) ω 1) (𝓝[>] (2*M)) (𝓝 0)) :
    ∃ I R, Tendsto (m.power n (schwarzschild M) ω (-1)) atTop (𝓝 I) ∧
      Tendsto (m.power n (schwarzschild M) ω 1) atTop (𝓝 R) ∧
      Tendsto (m.power n (schwarzschild M) ω (-1)) (𝓝[>] (2*M)) (𝓝 (I-R)) ∧
      0 ≤ R ∧ R ≤ I ∧ (∀ r, 2*M < r → 0 < energy m M ω r + energy n M ω r → R < I) := by
  obtain ⟨I, R, hi, hr, d⟩ := infinity hM hw hm.solves hn.solves
  have ht : Tendsto (m.power n (schwarzschild M) ω (-1)) (𝓝[>] (2*M)) (𝓝 (I-R)) := by
    have t := ho.sub_const (R-I)
    rw [show (0 : ℝ) - (R-I) = I-R by ring] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r h
    rw [← d r h, sub_sub_cancel]
  refine ⟨I, R, hi, hr, ht, ?_, ?_, ?_⟩
  · exact ge_of_tendsto hr (Eventually.of_forall fun _ => by unfold Mode.power; positivity)
  · exact sub_nonneg.mp (ge_of_tendsto ht
      (Eventually.of_forall fun _ => by unfold Mode.power; positivity))
  · exact fun _ h hne =>
      sub_pos.mp (strict_absorption hM hw hm.solves hn.solves ho ht h hne)

end PhyslibElectromagnetism.Curved.Multipole
