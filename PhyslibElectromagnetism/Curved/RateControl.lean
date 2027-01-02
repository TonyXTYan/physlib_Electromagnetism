/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RateSplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the two signed horizon coordinates

Combining the radial mass shell with the advanced time equation
controls both magnitudes, with no assumption about the finiteness
of the Boyer–Lindquist or advanced time coordinate.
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

/-- The remainder has a finite limit provided the other horizon
is excluded from the limiting radius. -/
theorem rest_limit (hr : Tendsto r (𝓝[<] T) (𝓝 r₀)) (hj : Tendsto j (𝓝[<] T) (𝓝 j₀))
    (hw : Tendsto w (𝓝[<] T) (𝓝 w₀)) (ho : r₀+h-2*M ≠ 0) (hp : 0 < j₀) (a Q : ℝ) :
    Tendsto (fun t => g.rest M a Q h (r t) (j t) (w t)) (𝓝[<] T)
      (𝓝 (g.rest M a Q h r₀ j₀ w₀)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ => g.rest M a Q h z.1 z.2.1 z.2.2) (r₀,j₀,w₀) := by
    have hn := hp.ne'
    unfold rest P Orbits.radial
    fun_prop (disch := first | exact ho | exact hn)
  exact hc.tendsto.comp (hr.prodMk_nhds (hj.prodMk_nhds hw))

variable {g}

/-- Cancellation when the auxiliary numerator has a nonzero limit. -/
private theorem half_limit {s d : ℝ → ℝ} {s₀ : ℝ} (g : Integrals) (M : ℝ)
    (hr : Tendsto r (𝓝[<] T) (𝓝 r₀)) (hd : Tendsto d (𝓝[<] T) (𝓝 s₀))
    (hn : s₀ ≠ 0) (hh : ∀ᶠ t in 𝓝[<] T, r t ≠ h)
    (he : ∀ᶠ t in 𝓝[<] T, s t * d t = -((r t-h)*(r t+h-2*M))*(g.μ*r t^2+g.K)) :
    ∃ y, Tendsto (fun t => s t / (2*(r t-h))) (𝓝[<] T) (𝓝 y) := by
  let f (z : ℝ × ℝ) := -(z.1+h-2*M)*(g.μ*z.1^2+g.K)/(2*z.2)
  have hc : ContinuousAt f (r₀,s₀) := by
    unfold f
    fun_prop (disch := exact mul_ne_zero two_ne_zero hn)
  refine ⟨_, (hc.tendsto.comp (hr.prodMk_nhds hd)).congr' ?_⟩
  filter_upwards [hh, he, hd.eventually_ne hn] with t ht ht' hd'
  change -(r t+h-2*M)*(g.μ*r t^2+g.K)/(2*d t) = _
  have hn' := sub_ne_zero.mpr ht
  field_simp
  linear_combination -ht'

private theorem ratio_limit (g : Integrals) (a Q : ℝ)
    (hr : Tendsto r (𝓝[<] T) (𝓝 r₀)) (hn : ∀ᶠ t in 𝓝[<] T, r t ≠ h)
    (he : r₀ ≠ h ∨ g.P a Q h = 0) :
    ∃ y, Tendsto (fun t => g.P a Q (r t)/(r t-h)) (𝓝[<] T) (𝓝 y) := by
  rcases he with he | he
  · have hc : Continuous (g.P a Q) := by unfold P Orbits.radial; fun_prop
    exact ⟨_, (hc.continuousAt.tendsto.comp hr).div
      (hr.sub_const h) (sub_ne_zero.mpr he)⟩
  · refine ⟨_, (((hr.add_const h).const_mul g.E).sub_const (g.q*Q)).congr' ?_⟩
    filter_upwards [hn] with t ht
    exact (g.critical_shift he ht).symm

/-- A nondegenerate orbit with finite limiting inverse Σ and limiting
radius away from the opposite horizon has finite U,V magnitudes.
This includes critical timelike encounters with the bifurcation. -/
theorem Rates.control (v : g.Rates M a Q h T r j w U V) (H : Simple M a Q h)
    (m : g.Motion M a Q T r j w) (hk : g.μ*h^2+g.K ≠ 0)
    (hj : Tendsto j (𝓝[<] T) (𝓝 j₀)) (hr : Tendsto r (𝓝[<] T) (𝓝 r₀))
    (ho : r₀+h-2*M ≠ 0) : ends T U V := by
  obtain ⟨b,l,hb,hw,hc,hR⟩ := m.limits hj
  obtain rfl := tendsto_nhds_unique hr hb
  have hn : ∀ᶠ t in 𝓝[<] T, r t ≠ h := by
    by_cases he : r₀ = h
    · exact m.off H hk hj (he ▸ hr)
    exact hr.eventually_ne he
  have hs := ((hr.add_const h).sub_const (2*M)).eventually_ne ho
  have hf := g.rest_limit hr hj hw ho hc a Q
  obtain ⟨hu,hv,hd⟩ := v.split H m hn hs
  have hz : Tendsto (fun t => U t * V t) (𝓝[<] T) (𝓝 (r₀-h)) :=
    (hr.sub_const h).congr' (v.product.mono fun _ he => he.symm)
  by_cases he : r₀ ≠ h ∨ g.P a Q h = 0
  · obtain ⟨b,ht⟩ := ratio_limit g a Q hr hn he
    apply difference_rate hu hv hz (c := j₀*(-b-2*g.rest M a Q h r₀ j₀ l))
    refine (hj.mul (ht.neg.sub (hf.const_mul 2))).congr' ?_
    filter_upwards [hd,hn] with t ht' hn'
    rw [ht'.1, ht'.2]
    have hp := sub_ne_zero.mpr hn'
    field_simp
    ring
  push Not at he
  obtain ⟨hh,hp⟩ := he
  subst r₀
  have hP : Tendsto (fun t => g.P a Q (r t)) (𝓝[<] T) (𝓝 (g.P a Q h)) := by
    have hC : Continuous (g.P a Q) := by unfold P Orbits.radial; fun_prop
    exact hC.continuousAt.tendsto.comp hr
  by_cases hl : l + g.P a Q h ≠ 0
  · obtain ⟨b,ht⟩ := half_limit (s := fun t => w t - g.P a Q (r t))
      g M hr (hw.add hP) hl hn (m.energy.mono fun _ ht => g.products H ht)
    exact one_rate hu hz ((hj.mul (ht.sub hf)).congr' (hd.mono fun _ ht => ht.1.symm))
  · have hl' : l - g.P a Q h ≠ 0 := by push Not at hl; intro he; apply hp; linarith
    obtain ⟨b,ht⟩ := half_limit (s := fun t => w t + g.P a Q (r t))
      g M hr (hw.sub hP) hl' hn (m.energy.mono fun _ ht =>
        (mul_comm _ _).trans (g.products H ht))
    obtain ⟨x,y,hx,hy⟩ := one_rate hv (z := h-h) (V := U)
      (hz.congr fun _ => mul_comm _ _) ((hj.mul (ht.add hf)).congr' (hd.mono fun _ ht => ht.2.symm))
    exact ⟨y,x,hy,hx⟩

end Integrals

end PhyslibElectromagnetism.Curved.Kruskal
