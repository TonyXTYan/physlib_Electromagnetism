/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Horizon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature obstruction at the charged ring

A coordinate pole of the Boyer–Lindquist metric is insufficient evidence
of a singularity. Instead contract the Ricci tensor calculated through
both horizons, in the signature (−,+,+,+) and units G = c = 1. The
result excludes any continuation preserving continuous curvature
invariants at Σ = 0 when Q is nonzero.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Kruskal
open SpaceTime Rotating
open Ingoing (frame sum4 pull)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "U₁" => (Sum.inr 0 : Idx)
local notation "Z₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h : ℝ} {x : SpaceTime 3}

open GeneralRelativity Filter

/-- Ricci with the first index raised, computed from the coordinate metric. -/
def endomorphism (C : CoordinateMetric 3) (x : SpaceTime 3) (i j : Idx) :=
  ∑ k, C.ginvComp x i k * C.ricciComp x k j

/-- Scalar Ricci contraction tr((g⁻¹ Ric)²). -/
def ricciSquare (C : CoordinateMetric 3) (x : SpaceTime 3) :=
  ∑ i, ∑ j, endomorphism C x i j * endomorphism C x j i

set_option maxHeartbeats 2200000 in
/-- The Ricci endomorphism has the same mixed shape as the Maxwell stress. -/
theorem raised (M Q : ℝ) (hx : Ingoing.regular a x) (i j : Idx) :
    endomorphism (Ingoing.chart M a Q) x i j =
      Q^2 / weight a x ^ 3 * shape a (x U₁ ^ 2 + a^2) (1 - x Z₂ ^ 2) i j := by
  simp only [endomorphism, Ingoing.chart_gi, Ingoing.ricci hx, sum4]
  obtain ⟨hs, hy⟩ := hx
  fin_cases i <;> fin_cases j <;>
    simp [Ingoing.inverse, Ingoing.source, shape, frame, Ingoing.radius_identity] <;>
    field_simp <;> ring

/-- The contraction is independent of mass and has no factors of Δ.
In particular, it is finite on both regular horizons. -/
theorem invariant_eq (M Q : ℝ) (hx : Ingoing.regular a x) :
    ricciSquare (Ingoing.chart M a Q) x = 4*Q^4 / weight a x ^ 4 := by
  have hs := hx.1
  simp only [ricciSquare, raised M Q hx, sum4]
  simp [shape, Ingoing.radius_identity]
  field_simp
  ring

/-- No approach to Σ = 0 through regular points can have a finite
Ricci-square limit for a charged solution. The filter may follow
any path, including one with varying latitude. -/
theorem no_limit {ι : Type*} {l : Filter ι} [l.NeBot] (M : ℝ) (hq : Q ≠ 0)
    {z : ι → SpaceTime 3} (hz : ∀ᶠ i in l, Ingoing.regular a (z i))
    (hs : Tendsto (fun i => weight a (z i)) l (𝓝 0)) (c : ℝ) :
    ¬ Tendsto (fun i => ricciSquare (Ingoing.chart M a Q) (z i)) l (𝓝 c) := by
  intro hf
  have hk : Tendsto (fun _ => 4*Q^4) l (𝓝 (c * (0 : ℝ)^4)) := by
    refine (hf.mul (hs.pow 4)).congr' ?_
    filter_upwards [hz] with i hi
    simp only [invariant_eq M Q hi, div_mul_cancel₀ _ (pow_ne_zero 4 hi.1)]
  have e : 4*Q^4 = c * (0 : ℝ)^4 := tendsto_nhds_unique tendsto_const_nhds hk
  exact (by positivity : 0 < 4*Q^4).ne' (by simpa using e)

/-- At a regular C² metric point this scalar is continuous. -/
theorem continuous_square {C : CoordinateMetric 3} (hx : Gravity.Regular C x) :
    ContinuousAt (ricciSquare C) x := by
  have cs {f : Idx → SpaceTime 3 → ℝ} (hf : ∀ i, ContinuousAt (f i) x) :
      ContinuousAt (fun y => ∑ i, f i y) x :=
    tendsto_finsetSum _ (fun i _ => hf i)
  unfold ricciSquare
  have he (i j : Idx) : ContinuousAt (fun y => endomorphism C y i j) x :=
    by
      unfold endomorphism
      exact cs fun k =>
        ((hx.diff_inv i k).continuousAt).mul (hx.continuous_ricci k j)
  exact cs fun i =>
    cs fun j => (he i j).mul (he j i)

/-- An invariant-preserving overlap into any regular C² coordinate metric
cannot acquire a limit point above the charged ring. -/
theorem no_regular_endpoint {ι : Type*} {l : Filter ι} [l.NeBot] (M : ℝ) (hq : Q ≠ 0)
    {z w : ι → SpaceTime 3} (hz : ∀ᶠ i in l, Ingoing.regular a (z i))
    (hs : Tendsto (fun i => weight a (z i)) l (𝓝 0))
    {C : CoordinateMetric 3} (hx : Gravity.Regular C x)
    (he : ∀ᶠ i in l, ricciSquare C (w i) = ricciSquare (Ingoing.chart M a Q) (z i)) :
    ¬ Tendsto w l (𝓝 x) :=
  fun hw => no_limit M hq hz hs _ (((continuous_square hx).tendsto.comp hw).congr' he)

/-- Fixed advanced time, latitude and azimuth give affinely parametrised
principal null lines. Their affine parameter r can take every real value
at non-equatorial latitude for nonzero spin. -/
def principal (v u φ r : ℝ) : SpaceTime 3 :=
  ⟨fun i => if i = V₀ then v else if i = U₁ then r else if i = Z₂ then u else φ⟩

/-- Exact domain of the principal lines, including r = 0 off the equator. -/
theorem principal_domain (a v u φ r : ℝ) (hy : 1 - u^2 ≠ 0) :
    Ingoing.regular a (principal v u φ r) ↔ r ≠ 0 ∨ (a ≠ 0 ∧ u ≠ 0) := by
  simp [Ingoing.regular, weight, sigma, principal, hy]
  constructor
  · contrapose!
    rintro ⟨hr, h⟩
    by_cases ha : a = 0
    · simp [hr, ha]
    · simp [hr, h ha]
  · rintro (hr|⟨ha, hu⟩) <;> positivity

/-- The coordinate tangent of the principal line is ∂ᵣ at every radius. -/
theorem tangent (v u φ r : ℝ) (i : Idx) :
    HasDerivAt (fun s => principal v u φ s i) (if i = U₁ then (1 : ℝ) else 0) r := by
  fin_cases i <;> simp [principal, hasDerivAt_const, hasDerivAt_id']

/-- The radial coordinate vector has zero norm and covariant acceleration
on its entire regular domain, without a sign assumption on r or Δ. -/
theorem affine (M Q : ℝ) (hx : Ingoing.regular a x) :
    (Ingoing.chart M a Q).gComp x U₁ U₁ = 0 ∧
    ∀ k, (Ingoing.chart M a Q).christoffel x k U₁ U₁ = 0 := by
  constructor
  · simp [Ingoing.metric, frame]
  · intro k
    rw [Ingoing.christoffel hx]
    simp [Ingoing.connection]

/-- Equatorial principal null geodesics meet a curvature singularity
at finite affine parameter. No finite curvature value at r = 0 gives
a continuous extension along them. -/
theorem incomplete (M a : ℝ) (hq : Q ≠ 0) (v φ c : ℝ) :
    ¬ Tendsto (fun r => ricciSquare (Ingoing.chart M a Q) (principal v 0 φ r))
      (𝓝[>] 0) (𝓝 c) := by
  refine no_limit M hq (z := principal v 0 φ) ?_ ?_ c
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (principal_domain _ _ _ _ _ (by norm_num)).mpr (.inl (ne_of_gt hr))
  · simpa [weight, sigma, principal] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).pow 2)

end PhyslibElectromagnetism.Curved.Kruskal
