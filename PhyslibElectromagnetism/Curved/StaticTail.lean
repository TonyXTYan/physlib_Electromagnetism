/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SelfForce
public import PhyslibElectromagnetism.Curved.SmithWill
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Static Schwarzschild self-force and the required history contribution

Compute acceleration and projected jerk along an explicit proper-time
worldline using Physlib's Levi-Civita connection. The local terms of
the DeWitt–Brehme–Hobbs model vanish separately for every static
Schwarzschild observer. Consequently any such decomposition reproducing
the Smith–Will radial limit must obtain it entirely from the history
term. This is a constraint on the integral, not a construction of the
retarded Green function.

The source in the axial electrostatic solution may be placed at any
latitude by choice of polar axis. We compare physical radial scalars
at equal areal radius and use a regular angular chart to evaluate
the local geometry of a stationary worldline.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SelfForce.Static
open GeneralRelativity GeneralRelativity.Metrics.Spherical Charged Filter
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "P₂" => (Sum.inr 1 : Idx)
local notation "F₃" => (Sum.inr 2 : Idx)

variable {M : ℝ} {x : SpaceTime 3}

/-- Stationary exterior observer has positive lapse, off the polar axes. -/
def Exterior (M : ℝ) (x : SpaceTime 3) :=
  0 < M ∧ 2*M < radius x ∧ Real.sin (polar x) ≠ 0

/-- Lapse at the observer's fixed position. -/
def lapse (M : ℝ) (x : SpaceTime 3) := Real.sqrt ((schwarzschild M).metricFn (radius x))

/-- Coordinate components of the static unit velocity. -/
def observer (M : ℝ) (x : SpaceTime 3) (i : Idx) : ℝ :=
  if i = T₀ then (lapse M x)⁻¹ else 0

/-- Worldline through x with proper-time parameter τ. -/
def line (M : ℝ) (x : SpaceTime 3) (τ : ℝ) : SpaceTime 3 :=
  ⟨fun i => x i + τ * observer M x i⟩

/-- The static velocity is the actual coordinate derivative of the line. -/
theorem tangent (M τ : ℝ) (x : SpaceTime 3) (i : Idx) :
    HasDerivAt (fun t => line M x t i) (observer M x i) τ := by
  simpa [line] using ((hasDerivAt_id' τ).mul_const (observer M x i)).const_add (x i)

private theorem radial (M τ : ℝ) (x : SpaceTime 3) : radius (line M x τ) = radius x := by
  simp [radius, line, observer]

private theorem angular (M τ : ℝ) (x : SpaceTime 3) : polar (line M x τ) = polar x := by
  simp [polar, line, observer]

/-- Conversion between the orthonormal frame and coordinate time is regular. -/
theorem lapse_pos (h : Exterior M x) : 0 < lapse M x ∧
    lapse M x ^ 2 = (schwarzschild M).metricFn (radius x) := by
  obtain ⟨hm, hr, _⟩ := h
  have hp : 0 < (schwarzschild M).metricFn (radius x) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < radius x)).mpr hr)
  exact ⟨Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le⟩

private theorem chart (h : Exterior M x) (τ : ℝ) :
    line M x τ ∈ regular (schwarzschild M) := by
  have hn := (lapse_pos h).1
  have he := (lapse_pos h).2
  obtain ⟨hm, hr, hs⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [radial]
    linarith
  · rw [radial, ← he]
    positivity
  · rwa [angular]

private theorem four (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f R₁ + f P₂ + f F₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

/-- The affine parameter is normalised to proper time. -/
theorem normalised (h : Exterior M x) (τ : ℝ) :
    pair (gComp (schwarzschild M) (line M x τ)) (observer M x) (observer M x) = -1 := by
  obtain ⟨hp, he⟩ := lapse_pos h
  simp only [pair, four]
  simp [observer, radial, ← he]
  field_simp

/-- Acceleration is radial and nonzero. In Schwarzschild coordinates
aʳ = M/r², including the contribution of the time connection. -/
theorem acceleration_eq (h : Exterior M x) (τ : ℝ) (i : Idx) :
    acceleration (toCoordinateMetric (schwarzschild M)) (line M x)
      (fun _ => observer M x) τ i =
      if i = R₁ then M / radius x ^ 2 else 0 := by
  obtain ⟨hp, he⟩ := lapse_pos h
  have hr := (chart h 0).1
  rw [radial] at hr
  have hc := chart h τ
  have hΓ := christoffel_eq _ _ hc (schwarzschild_differentiableAt M hc.1) hc.2.1
  simp only [acceleration, rate, four, hΓ]
  fin_cases i <;> simp [observer, Metrics.Spherical.christoffel, radial,
    schwarzschild_deriv M hr, ← he]
  field_simp

/-- Only the temporal component of covariant jerk survives. -/
theorem jerk_eq (h : Exterior M x) (τ : ℝ) (i : Idx) :
    jerk (toCoordinateMetric (schwarzschild M)) (line M x)
      (fun _ => observer M x) τ i =
      if i = T₀ then (M / radius x ^ 2)^2 / lapse M x ^ 3 else 0 := by
  obtain ⟨hp, he⟩ := lapse_pos h
  have hr := (chart h 0).1
  rw [radial] at hr
  have hc := chart h τ
  have hΓ := christoffel_eq _ _ hc (schwarzschild_differentiableAt M hc.1) hc.2.1
  simp only [jerk, rate, four, hΓ, acceleration_eq h]
  fin_cases i <;> simp [observer, Metrics.Spherical.christoffel, radial,
    schwarzschild_deriv M hr, ← he]
  field_simp

private theorem temporal (h : Exterior M x) (τ : ℝ) (w : Form)
    (hw : ∀ i, i ≠ T₀ → w i = 0) :
    project (gComp (schwarzschild M) (line M x τ)) (observer M x) w = 0 := by
  obtain ⟨hp, he⟩ := lapse_pos h
  apply project_parallel (normalised h τ) (-w T₀ / lapse M x)
  intro i
  simp only [lower, four]
  fin_cases i <;> simp [observer, radial, ← he, hw]
  field_simp

/-- The projected jerk and Ricci terms both vanish. The Ricci proof
only needs the off-diagonal components already verified in Physlib. -/
theorem local_zero (q : ℝ) (h : Exterior M x) (τ : ℝ) :
    let C := toCoordinateMetric (schwarzschild M)
    localPart q (C.gComp (line M x τ)) (C.ricciComp (line M x τ))
      (observer M x) (jerk C (line M x) (fun _ => observer M x) τ) = 0 := by
  let C := toCoordinateMetric (schwarzschild M)
  have hj : ∀ i, i ≠ T₀ → lower (gComp (schwarzschild M) (line M x τ))
      (jerk C (line M x) (fun _ => observer M x) τ) i = 0 := by
    intro i hi
    simp only [lower, C, four, jerk_eq h]
    simp [gComp_off _ _ hi]
  have hr : ∀ i, i ≠ T₀ → lower (C.ricciComp (line M x τ)) (observer M x) i = 0 := by
    intro i hi
    rw [lower, four]
    simp [observer, C, schwarzschild_ricciComp_eq_zero M _ (chart h τ) hi]
  have hm : C.gComp (line M x τ) = gComp (schwarzschild M) (line M x τ) :=
    funext fun i => funext fun j => toCoordinateMetric_gComp _ _ i j
  change localPart q (C.gComp (line M x τ)) (C.ricciComp (line M x τ))
    (observer M x) (jerk C (line M x) (fun _ => observer M x) τ) = 0
  funext i
  rw [localPart, hm, temporal h τ _ hj, temporal h τ _ hr]
  simp

/-- Physical radial component in the static orthonormal frame at proper
time τ. This includes the local terms before their cancellation. -/
def measured (M q : ℝ) (K : Kernel) (x : SpaceTime 3) (τ : ℝ) :=
  lapse M x * reaction (toCoordinateMetric (schwarzschild M)) q K
    (line M x) (fun _ => observer M x) τ R₁

/-- For a dominated history kernel the measured force is purely the
past integral of its radial electric component, multiplied by q². -/
theorem measured_eq (q : ℝ) (h : Exterior M x) {τ : ℝ} {K : Kernel}
    (hd : Dominated K τ (line M x τ)) :
    measured M q K x τ = q^2 *
      ∫ s in Set.Iio τ, field (fun y => K y s) (line M x τ) R₁ T₀ := by
  have hn := (lapse_pos h).1.ne'
  have he := local_zero q h τ
  dsimp only at he
  rw [measured, reaction, he, Pi.zero_apply, zero_add, tail, contract, four]
  simp [observer, history_field hd]
  field_simp

/-- For a charged static particle, agreement of the curved reaction
law with the independent neutral-hole electrostatic limit is equivalent
to a specific nonzero history integral. In particular, setting the
history term to zero cannot reproduce this field. -/
theorem compatible_iff {q : ℝ} (hq : q ≠ 0) (h : Exterior M x) {τ : ℝ} {K : Kernel}
    (hd : Dominated K τ (line M x τ)) :
    Tendsto (Copson.average M (radius x) q M) (𝓝[>] 0) (𝓝 (measured M q K x τ)) ↔
    (∫ s in Set.Iio τ, field (fun y => K y s) (line M x τ) R₁ T₀) =
      M / radius x ^ 3 := by
  have hl := Copson.finite_part q M h.1 h.2.1
  rw [measured_eq q h hd]
  constructor
  · intro he
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    rw [← mul_div_assoc]
    exact tendsto_nhds_unique he hl
  · intro he
    rw [he, ← mul_div_assoc]
    exact hl

/-- No history-free prescription using just the projected local terms
agrees with the radial force limit for a charged static source. -/
theorem local_insufficient {q : ℝ} (hq : q ≠ 0) (h : Exterior M x) (τ : ℝ) :
    let C := toCoordinateMetric (schwarzschild M)
    ¬ Tendsto (Copson.average M (radius x) q M) (𝓝[>] 0)
      (𝓝 (lapse M x * localPart q (C.gComp (line M x τ)) (C.ricciComp (line M x τ))
        (observer M x) (jerk C (line M x) (fun _ => observer M x) τ) R₁)) := by
  have he := local_zero q h τ
  dsimp only at he ⊢
  rw [he, Pi.zero_apply, mul_zero]
  intro hl
  have hz := tendsto_nhds_unique (Copson.finite_part q M h.1 h.2.1) hl
  have hm := h.1
  have hr : 0 < radius x := lt_trans (by positivity) h.2.1
  exact (by positivity : 0 < q^2*M / radius x ^ 3).ne' hz

end PhyslibElectromagnetism.Curved.SelfForce.Static
