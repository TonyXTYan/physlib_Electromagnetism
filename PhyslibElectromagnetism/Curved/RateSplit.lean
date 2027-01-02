/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation in the signed exponential coordinates

The advanced time equation has a pole at Δ = 0. Its residue in the
logarithmic V derivative is (w+P)/2. The U derivative has residue
(w−P)/2. On the mass shell the product of these numerators has a
factor Δ, so the appropriate quotient extends at a transverse
crossing. At a critical turn we instead cancel in their difference.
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

open Set Filter Topology

namespace Integrals

variable {T r₀ j₀ w₀ : ℝ} {r j w U V : ℝ → ℝ}
variable (g : Integrals)

/-- Surface gravity of a simple horizon. -/
def κ (M a h : ℝ) := (h-M)/(h^2+a^2)

/-- Affine logarithmic V velocity from the advanced time equation,
with j = 1/Σ, w = Σ dr/dτ. Used off both horizons. -/
def speed (M a Q h r j w : ℝ) :=
  κ M a h * j * ((r^2+a^2)*(w+g.P a Q r)/delta M a Q r +
    (a*g.L - g.E*(r^2+a^2-j⁻¹)))

/-- Part of the logarithmic derivative regular at the chosen root. -/
def rest (M a Q h r j w : ℝ) :=
  (κ M a h*(r+h)-1/2)/(r+h-2*M) * (w+g.P a Q r) +
    κ M a h * (a*g.L - g.E*(r^2+a^2-j⁻¹))

/-- Δ in terms of the chosen root and the other root 2M−h. -/
theorem factor_root (H : Simple M a Q h) (s : ℝ) :
    delta M a Q s = (s-h)*(s+h-2*M) := by
  have he := H.root
  unfold delta at *
  linear_combination he

/-- Split the advanced rate into its residue and its regular part. -/
theorem split_rate (H : Simple M a Q h) {s : ℝ} (hs : s ≠ h) (ho : s+h-2*M ≠ 0)
    (i v : ℝ) : g.speed M a Q h s i v =
      i*((v+g.P a Q s)/(2*(s-h))+g.rest M a Q h s i v) := by
  have hh := H.radius
  have he : κ M a h * (s^2+a^2) = (s+h-2*M)/2 + (s-h)*(κ M a h*(s+h)-1/2) := by
    unfold κ
    field_simp
    ring
  unfold speed rest
  rw [factor_root H]
  have hd := sub_ne_zero.mpr hs
  field_simp
  linear_combination 2 * i * (v+g.P a Q s) * he

/-- The pole in the difference of the rates cancels when P(h) = 0. -/
theorem critical_shift (hh : g.P a Q h = 0) {s : ℝ} (hs : s ≠ h) :
    g.P a Q s / (s-h) = g.E*(s+h) - g.q*Q := by
  rw [div_eq_iff (sub_ne_zero.mpr hs)]
  unfold P Orbits.radial at *
  linear_combination hh

/-- On the shell, rationalise either singular branch by the other. -/
theorem products (H : Simple M a Q h) {s v : ℝ} (hv : v^2 = g.R M a Q s) :
    (v-g.P a Q s)*(v+g.P a Q s) =
      -((s-h)*(s+h-2*M))*(g.μ*s^2+g.K) := by
  rw [← factor_root H]
  unfold R at hv
  linear_combination hv

/-- Differential data required only on the two open halves away from
the horizon. UV = r−h determines the other coordinate derivative. -/
structure Rates (M a Q h T : ℝ) (r j w U V : ℝ → ℝ) : Prop where
  product : ∀ᶠ t in 𝓝[<] T, U t * V t = r t - h
  velocity : ∀ᶠ t in 𝓝[<] T, r t ≠ h →
    DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ V t ∧
    logRate V t = g.speed M a Q h (r t) (j t) (w t)

variable {g}

/-- Recover both rates on the final horizon-free interval. -/
theorem Rates.split (v : g.Rates M a Q h T r j w U V) (H : Simple M a Q h)
    (m : g.Motion M a Q T r j w)
    (hn : ∀ᶠ t in 𝓝[<] T, r t ≠ h) (ho : ∀ᶠ t in 𝓝[<] T, r t+h-2*M ≠ 0) :
    live T U ∧ live T V ∧ ∀ᶠ t in 𝓝[<] T,
      logRate U t = j t*((w t-g.P a Q (r t))/(2*(r t-h))-g.rest M a Q h (r t) (j t) (w t)) ∧
      logRate V t = j t*((w t+g.P a Q (r t))/(2*(r t-h))+g.rest M a Q h (r t) (j t) (w t)) := by
  obtain ⟨a₀,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp v.product
  rw [live,live, ← eventually_and, ← eventually_and]
  filter_upwards [v.velocity, m.radius, hn, ho, Ioo_mem_nhdsLT (show a₀ < T from ha)]
    with t hvt hr ht hk hi
  have hf : (fun y => U y * V y) =ᶠ[𝓝 t] (fun y => r y - h) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi) he
  have hx : U t * V t = r t - h := he hi
  have hp := hx.trans_ne (sub_ne_zero.mpr ht)
  obtain ⟨hu,hv,hv'⟩ := hvt ht
  have hu' : U t ≠ 0 := left_ne_zero_of_mul hp
  have hvn : V t ≠ 0 := right_ne_zero_of_mul hp
  rw [g.split_rate H ht hk] at hv'
  refine ⟨⟨hu,hu'⟩,⟨hv,hvn⟩,?_,hv'⟩
  have e := (hu.hasDerivAt.mul hv.hasDerivAt).unique
    ((hr.sub_const h).congr_of_eventuallyEq hf)
  have e' : logRate U t + logRate V t = j t*w t/(r t-h) := by
    rw [← hx, logRate, logRate]
    field_simp
    linear_combination e
  rw [hv'] at e'
  have hd := sub_ne_zero.mpr ht
  rw [eq_sub_of_add_eq e']
  field_simp
  ring

end Integrals

end PhyslibElectromagnetism.Curved.Kruskal
