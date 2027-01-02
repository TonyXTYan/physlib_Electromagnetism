/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Angular
public import PhyslibElectromagnetism.Curved.Scattering
import Mathlib.Tactic.FinCases

/-!
# Axial electromagnetic waves of every positive degree

Take the oriented static spherical chart and Gaussian units (G = c = 1)
of `Scattering`. Aφ = T(t)R(r)Uₗ(cos θ) is a separated axisymmetric
odd-parity ansatz. We prove both vacuum Maxwell equations reduce to the
spin-one equation with barrier ℓ(ℓ+1) f/r². At an angular or temporal
node the instantaneous azimuthal divergence vanishes automatically, so
only the reverse implication requires a non-node.

The ℓ = 1 specialisation agrees with the dipole, including its tortoise
momentum, current and power normalisation. No radial endpoint regularity
or existence of scattering solutions is implicit.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Multipole
open GeneralRelativity.Metrics.Spherical Scattering Angular SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)

variable {x : SpaceTime 3} {S : StaticSphericalMetric}

/-- The axial mode has only an azimuthal potential component. -/
def potential (l : ℕ) (m : Mode) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = φ₃ then product m.T m.R (profile l) x else 0

/-- The first multipole specialises to the existing dipole. -/
theorem first (m : Mode) : potential 1 m = m.potential := by
  unfold potential
  rw [show profile 1 = fun θ => Real.sin θ ^ 2 from funext dipole]
  rfl

/-- Tortoise radial equation for the common spin-one potential. -/
def radial (l : ℕ) (m : Mode) (S : StaticSphericalMetric) (ω r : ℝ) : ℝ :=
  S.metricFn r * deriv (m.momentum S) r +
    (ω^2 - eigen l * S.metricFn r / r^2) * m.R r

/-- Degree one recovers the dipole radial operator. -/
theorem radial_first (m : Mode) (S : StaticSphericalMetric) (ω r : ℝ) :
    radial 1 m S ω r = m.radialEquation S ω r := by
  norm_num [radial, Mode.radialEquation, eigen]

variable (l : ℕ) (m : Mode)

/-- The potential construction gives the Bianchi equation without any
radial equation. -/
theorem homogeneous (hR : ContDiffAt ℝ 2 m.R (radius x)) :
    closed (field (potential l m)) x := by
  apply bianchi
  intro i
  by_cases hi : i = φ₃
  · simp only [potential, hi, ite_true, product, radius, polar]
    exact (((m.time.comp (contDiff_coord t₀ 2)).contDiffAt.mul
      (hR.comp x (contDiffAt_coord r₁ 2 x))).mul
      ((profile_smooth l).comp (contDiff_coord θ₂ 2)).contDiffAt)
  · simp [potential, hi, contDiffAt_const]

private theorem partial_product {a b c : ℝ → ℝ} {a' b' c' : ℝ}
    (ha : HasDerivAt a a' (x t₀)) (hb : HasDerivAt b b' (radius x))
    (hc : HasDerivAt c c' (polar x)) (i : Idx) :
    ∂_ i (product a b c) x =
      (a' * (if i = t₀ then 1 else 0) * b (radius x) +
        a (x t₀) * (b' * (if i = r₁ then 1 else 0))) * c (polar x) +
      a (x t₀) * b (radius x) * (c' * (if i = θ₂ then 1 else 0)) := by
  have da : DifferentiableAt ℝ (fun y : SpaceTime 3 => a (y t₀)) x := ha.differentiableAt.comp x (differentiableAt_coord t₀ x)
  have db : DifferentiableAt ℝ (fun y : SpaceTime 3 => b (y r₁)) x := hb.differentiableAt.comp x (differentiableAt_coord r₁ x)
  have dc : DifferentiableAt ℝ (fun y : SpaceTime 3 => c (y θ₂)) x := hc.differentiableAt.comp x (differentiableAt_coord θ₂ x)
  unfold product radius polar
  rw [deriv_mul_at i (f := fun y => a (y t₀) * b (y r₁)) (da.mul db) dc,
    deriv_mul_at i da db, deriv_comp_coord _ _ t₀ x ha,
    deriv_comp_coord _ _ r₁ x hb, deriv_comp_coord _ _ θ₂ x hc]

private theorem raised (S : StaticSphericalMetric) (F : Tensor) (i j : Idx) :
    raise (ginvComp S x) F i j = ginvComp S x i i * ginvComp S x j j * F i j := by
  unfold raise
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · intro k _ hk
    rw [ginvComp_off S x hk.symm, mul_zero, zero_mul]
  · simp
  · intro k _ hk
    simp [ginvComp_off S x hk.symm]
  · simp

private def column (S : StaticSphericalMetric) (i : Idx) : SpaceTime 3 → ℝ :=
  if i = t₀ then product (fun t => -deriv m.T t) (fun r => m.R r / S.metricFn r) (factor l)
  else if i = r₁ then product m.T (m.momentum S) (factor l)
  else if i = θ₂ then product m.T (fun r => m.R r / r^2) (polarFlux l)
  else fun _ => 0

private theorem density (hR : ContDiffAt ℝ 2 m.R (radius x)) (hx : x ∈ regular S)
    (hs : 0 < Real.sin (polar x)) (i : Idx) :
    flux Radial.weight (ginvComp S) (field (potential l m)) x i φ₃ = column l m S i x := by
  have ht := (m.time.differentiable (by decide) (x t₀)).hasDerivAt
  have hr := (hR.differentiableAt (by decide)).hasDerivAt
  have hc := profile_deriv l (polar x)
  rw [flux, raised]
  have hi : i = t₀ ∨ i = r₁ ∨ i = θ₂ ∨ i = φ₃ := by
    rcases i with i | i <;> fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [Radial.weight, abs_of_pos hs, field, curl, potential, deriv_const_at,
      partial_product ht hr hc, column] <;>
    simp only [product, profile_eq, Mode.momentum] <;> field_simp [hx.1, hx.2.1, hs.ne']

private theorem mom_diff {r : ℝ} (hR : ContDiffAt ℝ 2 m.R r)
    (hf : DifferentiableAt ℝ S.metricFn r) : DifferentiableAt ℝ (m.momentum S) r :=
  hf.mul ((hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide))

private theorem column_derivatives (hR : ContDiffAt ℝ 2 m.R (radius x)) (hx : x ∈ regular S)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    ∂_ t₀ (column l m S t₀) x =
      -deriv (deriv m.T) (x t₀) * (m.R (radius x) / S.metricFn (radius x)) *
        factor l (polar x) ∧
    ∂_ r₁ (column l m S r₁) x =
      m.T (x t₀) * deriv (m.momentum S) (radius x) * factor l (polar x) ∧
    ∂_ θ₂ (column l m S θ₂) x =
      m.T (x t₀) * (m.R (radius x) / (radius x)^2) * (-eigen l * factor l (polar x)) ∧
    ∀ j, ∂_ φ₃ (column l m S j) x = 0 := by
  have ht := m.time.differentiable (by decide) (x t₀)
  have hr := hR.differentiableAt (by decide)
  have a := (m.time.differentiable_deriv_two (x t₀)).hasDerivAt.fun_neg
  have b : DifferentiableAt ℝ (fun r => m.R r / S.metricFn r) (radius x) := hr.div hf hx.2.1
  have c := mom_diff m hR hf
  have d : DifferentiableAt ℝ (fun r => m.R r / r^2) (radius x) :=
    hr.div ((hasDerivAt_id' (radius x)).differentiableAt.pow 2) (pow_ne_zero 2 hx.1)
  have e := (factor_diff l (polar x)).hasDerivAt
  have ct := partial_product a b.hasDerivAt e
  have cr := partial_product ht.hasDerivAt c.hasDerivAt e
  have cp := partial_product ht.hasDerivAt d.hasDerivAt (polarFlux_deriv l _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [column, ct]
  · simp [column, cr]
  · simp [column, cp]
  · intro j
    unfold column
    split_ifs <;> simp [ct, cr, cp, deriv_const_at]

/-- Full divergence, without dividing by a possibly vanishing mode. In
particular the angular derivative supplies the eigenvalue in the barrier. -/
theorem divergence_eq (hR : ContDiffAt ℝ 2 m.R (radius x))
    (hx : x ∈ regular S) (hs : 0 < Real.sin (polar x))
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (ω : ℝ)
    (osc : deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀)) (j : Idx) :
    divergence (flux Radial.weight (ginvComp S) (field (potential l m))) x j =
      if j = φ₃ then m.T (x t₀) * factor l (polar x) / S.metricFn (radius x) *
        radial l m S ω (radius x) else 0 := by
  have nh : ∀ᶠ y in 𝓝 x, y ∈ regular S ∧ 0 < Real.sin (polar y) :=
    (eventually_regular S hx hf.continuousAt).and
      ((Real.continuous_sin.continuousAt.comp (differentiableAt_coord θ₂ x).continuousAt).eventually
        (lt_mem_nhds hs))
  have hd (i : Idx) :
      (fun y => flux Radial.weight (ginvComp S) (field (potential l m)) y i φ₃) =ᶠ[𝓝 x]
      column l m S i := by
    have hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 m.R (radius y) :=
      (differentiableAt_coord r₁ x).continuousAt.eventually (hR.eventually (by simp))
    exact (nh.and hr).mono (fun _ hy => density l m hy.2 hy.1.1 hy.1.2 i)
  obtain ⟨ht,hr,hp,hφ⟩ := column_derivatives l m hR hx hf
  by_cases hj : j = φ₃
  · subst j
    have four (f : Idx → ℝ) : ∑ i, f i = f t₀ + (f r₁ + (f θ₂ + f φ₃)) := by
      simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
    rw [divergence, four]
    simp only [deriv_congr_nhds _ (hd _), ht, hr, hp, hφ, ite_true, osc, radial]
    field_simp [hx.2.1, hx.1]
    ring
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = φ₃
    · subst i
      have e : (fun y => flux Radial.weight (ginvComp S) (field (potential l m)) y φ₃ j) =ᶠ[𝓝 x]
          fun y => -column l m S j y := by
        filter_upwards [hd j] with y hy
        rw [← hy]
        unfold flux
        rw [raise_skew _ _ (field_skew (potential l m) y) φ₃ j, mul_neg]
      rw [deriv_congr_nhds _ e, deriv_neg_at, hφ, neg_zero]
    · have e : (fun y => flux Radial.weight (ginvComp S) (field (potential l m)) y i j) =
          fun _ => 0 := by
        funext y
        simp [flux, raised, field, curl, potential, hi, hj, deriv_const_at]
      rw [e, deriv_const_at]

/-- For any static spherical profile differentiable at the chosen radius,
vacuum Maxwell at a non-node is equivalent to the radial equation. -/
theorem vacuum_iff (hR : ContDiffAt ℝ 2 m.R (radius x))
    (hx : x ∈ regular S) (hs : 0 < Real.sin (polar x))
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (ω : ℝ)
    (osc : deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀))
    (ht : m.T (x t₀) ≠ 0) (hp : factor l (polar x) ≠ 0) :
    (closed (field (potential l m)) x ∧ ∀ j,
      divergence (flux Radial.weight (ginvComp S) (field (potential l m))) x j = 0) ↔
      radial l m S ω (radius x) = 0 := by
  have h := divergence_eq l m hR hx hs hf ω osc
  constructor
  · intro e
    have a := e.2 φ₃
    rw [h, ite_eq_left rfl] at a
    exact (mul_eq_zero.mp a).resolve_left (div_ne_zero (mul_ne_zero ht hp) hx.2.1)
  · intro hr
    exact ⟨homogeneous l m hR, fun j => by simp [h, hr]⟩

/-- All positive degrees peak at the same photon sphere in Schwarzschild.
The peak height scales with the angular eigenvalue. -/
theorem peak (hl : 0 < l) {M r : ℝ} (hM : 0 < M) (hr : 2*M < r) :
    let V := eigen l * (schwarzschild M).metricFn r / r^2
    0 < V ∧ V ≤ eigen l / (27*M^2) ∧ (V = eigen l / (27*M^2) ↔ r = 3*M) := by
  obtain ⟨hp, hb, he⟩ := Scattering.barrier_peak hM hr
  have h : 0 < eigen l / 2 := by unfold eigen; positivity
  dsimp only
  rw [show eigen l * (schwarzschild M).metricFn r / r^2 =
    eigen l / 2 * (2 * (schwarzschild M).metricFn r / r^2) by ring,
    show eigen l / (27*M^2) = eigen l / 2 * (2 / (27*M^2)) by ring]
  exact ⟨mul_pos h hp, mul_le_mul_of_nonneg_left hb h.le, (mul_right_inj' h.ne').trans he⟩

/-- An exterior radial solution. Only pointwise C² regularity in the open
exterior is required. -/
def solution (M ω : ℝ) : Prop :=
  ∀ r, 2*M < r → ContDiffAt ℝ 2 m.R r ∧ radial l m (schwarzschild M) ω r = 0

/-- A regular Maxwell sample at a non-node for every exterior radius.
The sample's time and latitude may depend on the radius. -/
def samples (M ω : ℝ) : Prop :=
  ∀ r, 2*M < r → ContDiffAt ℝ 2 m.R r ∧
    ∃ x, radius x = r ∧ x ∈ regular (schwarzschild M) ∧
      0 < Real.sin (polar x) ∧ m.T (x t₀) ≠ 0 ∧ factor l (polar x) ≠ 0 ∧
      deriv (deriv m.T) (x t₀) = -ω^2 * m.T (x t₀) ∧
      ∀ j, divergence (flux Radial.weight (ginvComp (schwarzschild M))
        (field (potential l m))) x j = 0

variable {l m} {M ω : ℝ}

/-- Sampled Maxwell equations imply the radial ODE on the open exterior. -/
theorem samples.solves (h : samples l m M ω) : solution l m M ω := by
  intro r hr
  obtain ⟨hR, x, rfl, hx, hs, ht, hp, osc, vac⟩ := h r hr
  exact ⟨hR, (vacuum_iff l m hR hx hs (schwarzschild_differentiableAt M hx.1)
    ω osc ht hp).mp ⟨homogeneous l m hR, vac⟩⟩

/-- Strictly positive exterior lapse factor in the Schwarzschild chart. -/
theorem exterior_lapse (hM : 0 < M) {r : ℝ} (hr : 2*M < r) :
    0 < (schwarzschild M).metricFn r :=
  sub_pos.mpr ((div_lt_one (lt_trans (by positivity : 0 < 2*M) hr)).mpr hr)

/-- Local regularity of the tortoise momentum, without extending through
the horizon. -/
theorem solution.momentum_diff (h : solution l m M ω) (hM : 0 < M)
    {r : ℝ} (hr : 2*M < r) :
    DifferentiableAt ℝ (m.momentum (schwarzschild M)) r :=
  mom_diff m (h r hr).1
    (schwarzschild_differentiableAt M (lt_trans (by positivity : 0 < 2*M) hr).ne')

/-- The radial Wronskian is constant, including at nodes and at turning
points. Only the real potential and common frequency and degree enter. -/
theorem current_const {n : Mode} (hM : 0 < M) (hm : solution l m M ω)
    (hn : solution l n M ω) {a b : ℝ} (ha : 2*M < a) (hb : 2*M < b) :
    m.current n (schwarzschild M) a = m.current n (schwarzschild M) b := by
  have hd (r : ℝ) (hr : 2*M < r) :
      HasDerivAt (m.current n (schwarzschild M)) 0 r := by
    obtain ⟨dm, sm⟩ := hm r hr
    obtain ⟨dn, sn⟩ := hn r hr
    have p := (dm.differentiableAt (by decide)).hasDerivAt
    have q := (dn.differentiableAt (by decide)).hasDerivAt
    apply ((p.mul (hn.momentum_diff hM hr).hasDerivAt).sub
      (q.mul (hm.momentum_diff hM hr).hasDerivAt)).congr_deriv
    apply mul_left_cancel₀ (exterior_lapse hM hr).ne'
    unfold radial at sm sn
    rw [show n.momentum (schwarzschild M) r =
          (schwarzschild M).metricFn r * deriv n.R r from rfl,
        show m.momentum (schwarzschild M) r =
          (schwarzschild M).metricFn r * deriv m.R r from rfl]
    linear_combination m.R r * sn - n.R r * sm
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ha hb

end PhyslibElectromagnetism.Curved.Multipole
