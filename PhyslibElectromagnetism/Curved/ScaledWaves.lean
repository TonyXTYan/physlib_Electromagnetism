/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.ChannelSpace

/-!
# Rescaling scattering states

Scaling both radial quadratures by a real constant scales both
coordinate fields, as well as all four complex asymptotic traces.
The time and angular functions keep their normalisation.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Scattering Interaction

variable {l : ℕ} {M ω : ℝ} {m n : Mode} {A B T R : ℂ}

/-- Scale the radial function alone. -/
def scaled (a : ℝ) (m : Mode) : Mode := ⟨m.T, fun r => a * m.R r, m.time⟩

private theorem scale_momentum (a : ℝ) (m : Mode) (S : StaticSphericalMetric) :
    (scaled a m).momentum S = fun r => a * m.momentum S r := by
  funext r
  simp only [Mode.momentum, scaled, deriv_const_mul_field]
  ring

private theorem scale_solution (a : ℝ) (h : Multipole.solution l m M ω) :
    Multipole.solution l (scaled a m) M ω := by
  intro r hr
  obtain ⟨hc,he⟩ := h r hr
  refine ⟨contDiffAt_const.mul hc, ?_⟩
  rw [Multipole.radial, scale_momentum, deriv_const_mul_field]
  unfold Multipole.radial at he
  simp only [scaled]
  linear_combination a * he

private theorem scale_trace (a : ℝ) {s : Filter ℝ} {v : ℝ × ℝ} (h : traceAt m M ω s v) :
    traceAt (scaled a m) M ω s (a • v) := by
  have e : data (scaled a m) M ω = fun r => a • data m M ω r := by
    funext r
    simp only [data, scale_momentum]
    simp only [scaled, coefficients]
    ext <;> simp <;> ring
  rw [traceAt, e]
  exact Tendsto.const_smul h a

private theorem scale_ports (a : ℝ) {s : Filter ℝ} (h : ports m n M ω s A B) :
    ports (scaled a m) (scaled a n) M ω s (a • A) (a • B) := by
  have e : realData (a • A) (a • B) = a • realData A B := by
    ext <;> simp [realData, mul_add, mul_sub]
  have f : imagData (a • A) (a • B) = a • imagData A B := by
    ext <;> simp [imagData, mul_add, mul_sub]
  rw [ports, e, f]
  exact ⟨scale_trace a h.1, scale_trace a h.2⟩

/-- The rescaled radial solutions have the corresponding scaled
incoming and outgoing amplitudes at both ends. -/
theorem Harmonic.scale (h : Harmonic l M ω m n A B T R) (a : ℝ) :
    Harmonic l M ω (scaled a m) (scaled a n) (a • A) (a • B) (a • T) (a • R) :=
  ⟨⟨scale_solution a h.state.re, scale_solution a h.state.im,
    scale_ports a h.state.horizon, scale_ports a h.state.infinity⟩, h.cosine, h.sine⟩

private theorem scale_deriv (a : ℝ) (f : SpaceTime 3 → ℝ) (i : Idx) (x : SpaceTime 3) :
    ∂_ i (fun y => a * f y) x = a * ∂_ i f x := by
  by_cases ha : a = 0
  · simp [ha, SpaceTime.deriv_eq]
  let := invertibleOfNonzero ha
  simp only [SpaceTime.deriv_eq]
  change fderiv ℝ (a • f) x _ = _
  rw [fderiv_const_smul_of_invertible]
  rfl

private theorem scale_field (a : ℝ) (l k : ℕ) (δ : ℝ) (m : Mode) :
    field (potential l k δ (scaled a m)) = a • field (potential l k δ m) := by
  have h (x : SpaceTime 3) (i : Idx) :
      potential l k δ (scaled a m) x i = a * potential l k δ m x i := by
    simp only [potential, separated, scaled]
    split_ifs <;> ring
  funext x i j
  simp only [field, curl, h, scale_deriv, Pi.smul_apply, smul_eq_mul, mul_sub]

private theorem scale_star (a : ℝ) (S : StaticSphericalMetric) (G : SpaceTime 3 → Tensor) :
    star S (a • G) = a • star S G := by
  funext x i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [star, dual, complement, flux, raised, Pi.smul_apply, smul_eq_mul]
  all_goals try split_ifs
  all_goals ring

/-- The physical two-form scales exactly as the incoming trace. -/
theorem Channel.scale (c : Channel) (a M : ℝ) (m n : Mode) :
    c.field M (scaled a m) (scaled a n) = a • c.field M m n := by
  have e : wave c.degree c.order c.phase (scaled a m) (scaled a n) =
      a • wave c.degree c.order c.phase m n := by
    rw [wave, wave, scale_field, scale_field, smul_add]
  unfold field
  split_ifs
  · rw [electricWave, electricWave, e, scale_star]
  · exact e

end PhyslibElectromagnetism.Curved.SphericalWave
