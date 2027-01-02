/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Canonical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuing canonical identities across coordinate poles

The stationary equations may fail to be meaningful at an axis or
horizon. They suffice on a dense subset when the relevant real
quantities and their first derivatives extend continuously. The
extension argument recovers Carter conservation and the nonsingular
radial equations on the entire final interval.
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

namespace Canonical
variable {d : Data} {T t : ℝ} {r j w K : ℝ → ℝ}

/-- Pointwise first-order regularity of a real coordinate. -/
def COne (f : ℝ → ℝ) (u : ℝ) := DifferentiableAt ℝ f u ∧ ContinuousAt (deriv f) u

/-- Canonical data on a dense subset of a final interval, with
continuous first derivatives of r, w and the angular Carter expression. -/
structure DenseData (d : Data) (M a Q T : ℝ) (r j w K : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, COne r t ∧ COne w t ∧ COne K t ∧ ContinuousAt j t
  ordinary : ∀ᶠ t in 𝓝[<] T, ∃ᶠ s in 𝓝 t, At d M a Q s r j w K

private theorem local_tail {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[<] T, P s) :
    ∀ᶠ t in 𝓝[<] T, ∀ᶠ s in 𝓝 t, P s := by
  obtain ⟨u,hu,hp⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT (show u < T from hu)] with t ht
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hp

private theorem extend {f v : ℝ → ℝ} (hf : COne f t) (hv : ContinuousAt v t)
    (he : ∃ᶠ s in 𝓝 t, HasDerivAt f (v s) s) : HasDerivAt f (v t) t := by
  apply hf.1.hasDerivAt.congr_deriv
  exact tendsto_nhds_unique_of_frequently_eq hf.2.tendsto hv.tendsto
    (he.mono fun _ h => h.deriv)

/-- On the entire final segment K is constant, even across the
exceptional set. No sign of the polar momentum is imposed. -/
theorem DenseData.conserved (z : DenseData d M a Q T r j w K) (hm : 0 ≤ d.μ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, K t = C := by
  have he : ∀ᶠ t in 𝓝[<] T, HasDerivAt K 0 t := by
    filter_upwards [z.regular,z.ordinary] with t ht hs
    exact extend (v := fun _ => 0) ht.2.2.1 continuousAt_const (hs.mono fun _ h => h.carter)
  obtain ⟨u,hu,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (he.and z.ordinary)
  obtain ⟨v,hv⟩ := exists_between (show u < T from hu)
  obtain ⟨s,hs,hx⟩ := ((h hv).2.and_eventually
    (isOpen_Ioo.mem_nhds hv : ∀ᶠ x in 𝓝 v, x ∈ Ioo u T)).exists
  refine ⟨K s, hs.nonnegative hm, ?_⟩
  have hconst (x y : ℝ) (hx : x ∈ Ioo u T) (hy : y ∈ Ioo u T) (hle : x ≤ y) : K y = K x := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) (f' := fun _ => 0)
      (fun l hl => (h (show l ∈ Ioo u T from
        ⟨hx.1.trans_le hl.1,hl.2.trans_lt hy.2⟩)).1.hasDerivWithinAt)
      (fun _ _ => by simp) y (right_mem_Icc.mpr hle)
  filter_upwards [Ioo_mem_nhdsLT (show u < T from hu)] with t ht
  exact (le_total s t).elim (hconst s t hx ht) (fun hl => (hconst t s ht hx hl).symm)

/-- Both radial differential equations and the mass-shell constraint
hold throughout the interval after extension by continuity. -/
theorem DenseData.radial (z : DenseData d M a Q T r j w K)
    {C : ℝ} (hc : ∀ᶠ s in 𝓝[<] T, K s = C) :
    ∀ᶠ t in 𝓝[<] T, HasDerivAt r (j t*w t) t ∧
      HasDerivAt w (j t*(d.integrals C).accel M a Q (r t)) t ∧
      w t^2 = (d.integrals C).R M a Q (r t) := by
  filter_upwards [z.regular,z.ordinary,local_tail hc] with t ht hs hk
  have hr := ht.1.1.continuousAt
  have hw := ht.2.1.1.continuousAt
  have hj := ht.2.2.2
  have ha : Continuous ((d.integrals C).accel M a Q) := by
    unfold Integrals.accel Integrals.P Orbits.radial delta
    fun_prop
  have hR : Continuous ((d.integrals C).R M a Q) := by
    unfold Integrals.R Integrals.P Orbits.radial delta
    fun_prop
  refine ⟨extend (v := fun s => j s*w s) ht.1 (hj.mul hw)
    (hs.mono fun _ h => h.evolve.1), ?_, ?_⟩
  · refine extend (v := fun s => j s*(d.integrals C).accel M a Q (r s))
      ht.2.1 (hj.mul (ha.continuousAt.comp hr)) ?_
    exact (hs.and_eventually hk).mono fun _ h => h.2 ▸ h.1.evolve.2.1
  · refine tendsto_nhds_unique_of_frequently_eq (hw.tendsto.pow 2)
      (hR.continuousAt.tendsto.comp hr.tendsto) ?_
    exact (hs.and_eventually hk).mono fun _ h => h.2 ▸ h.1.evolve.2.2

variable {E : Type*} {I : Set ℝ}

/-- In the chosen spherical family, both signed coordinates are C¹
and their time origin is locally related to stationary time by the
integrated radial primitive wherever the stationary data are regular. -/
def Matching (d : Data) (M a Q h T : ℝ) (r j w K : ℝ → ℝ)
    (f : Shell a h I → E) (γ : ℝ → E) :=
  ∀ z : ℝ → Shell a h I, (∀ᶠ t in 𝓝[<] T, f (z t) = γ t) →
    ∀ᶠ t in 𝓝[<] T, COne (Ucoord ∘ z) t ∧ COne (Vcoord ∘ z) t ∧
      (At d M a Q t r j w K → Exponential d M a Q h t r (Vcoord ∘ z))

/-- Continuation of the signed rate to all points off the root in this
family, including isolated encounters with the rotation axis. -/
theorem DenseData.rates {γ : ℝ → E} {f : Shell a h I → E}
    (z : DenseData d M a Q T r j w K) (H : Simple M a Q h)
    (hm : Matching d M a Q h T r j w K f γ)
    (hr : ∀ t y, f y = γ t → r t = radius h (base y))
    (ho : ∀ x ∈ I, x+h-2*M ≠ 0)
    (hj : ∀ t, 0 < j t) {C : ℝ} (hc : ∀ᶠ s in 𝓝[<] T, K s = C) :
    obeys M a Q h T (d.integrals C) r j w f γ := by
  intro y hy
  have hm' := hm y hy
  filter_upwards [z.regular,z.ordinary,hy,hm',local_tail (hc.and (hy.and hm'))]
    with t ht hs ht' hmt hlocal
  intro hn
  have he := hr t _ ht'
  have hv : Vcoord (y t) ≠ 0 := by
    intro hv
    apply hn
    rw [he]
    change h + Ucoord (y t) * Vcoord (y t) = h
    rw [hv, mul_zero, add_zero]
  have hΔ : delta M a Q (r t) ≠ 0 := by
    rw [Integrals.factor_root H]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (ho _ (he.symm ▸ (y t).property.1))
  have hz : ContinuousAt (fun s => (d.integrals C).speed M a Q h (r s) (j s) (w s)) t := by
    have h₁ := ht.1.1.continuousAt
    have h₂ := ht.2.1.1.continuousAt
    have h₃ := ht.2.2.2
    have h₄ := (hj t).ne'
    unfold Integrals.speed Integrals.P Orbits.radial
    have h₅ : ContinuousAt (fun s => delta M a Q (r s)) t := by unfold delta; fun_prop
    fun_prop (disch := first | exact hΔ | exact h₄)
  refine ⟨hmt.1.1,hmt.2.1.1,?_⟩
  have hv' : (Vcoord ∘ y) t ≠ 0 := hv
  have ha : ContinuousAt (logRate (Vcoord ∘ y)) t :=
    hmt.2.1.2.div hmt.2.1.1.continuousAt hv'
  apply tendsto_nhds_unique_of_frequently_eq ha.tendsto hz.tendsto
  have hh := hmt.2.1.1.continuousAt.eventually_ne hv'
  apply (hs.and_eventually (hh.and hlocal)).mono
  rintro u ⟨h₁,h₂,h₃,_,_,h₅,h₆⟩
  rw [← h₃]
  exact h₁.speed (h₆ h₁) h₅.1 h₂

variable {k : ℝ} {p : Pair M a Q h k} {γ : ℝ → p.Spacetime}

/-- Canonical equations on a dense set in the tower. The angular
parameter can change charts. Only the regular scalar K and the Mino
velocity w need C¹ extensions across the exceptional set. -/
structure Trajectory (p : Pair M a Q h k) (d : Data) (T : ℝ)
    (γ : ℝ → p.Spacetime) (w K : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t
  phase : DenseData d M a Q T (p.radial ∘ γ) (p.clock ∘ γ) w K
  outer : Matching d M a Q h T (p.radial ∘ γ) (p.clock ∘ γ) w K (Weld.left p.join.physical) γ
  inner : Matching d M a Q k T (p.radial ∘ γ) (p.clock ∘ γ) w K (Weld.right p.join.physical) γ

/-- Carter's constant, both radial equations and the two horizon
rate laws follow from the ordinary Hamilton equations by continuity. -/
theorem Trajectory.separate (v : Trajectory p d T γ w K) (hm : 0 ≤ d.μ) :
    ∃ C, 0 ≤ C ∧ (∀ᶠ t in 𝓝[<] T, K t = C) ∧ p.Orbit (d.integrals C) T γ w := by
  obtain ⟨C,hp,hc⟩ := v.phase.conserved hm
  have he := v.phase.radial hc
  have hsum := p.sum_roots
  refine ⟨C,hp,hc,v.regular,he.mono fun _ ht => ht.1,he.mono fun _ ht => ht.2.1,
    he.mono fun _ ht => ht.2.2,?_,?_⟩
  · apply v.phase.rates p.outer v.outer _ _ (fun t => (p.clock_bounds (γ t)).1) hc
    · intro t y hy
      rw [Function.comp_apply,← hy]
      rfl
    · intro x hx
      change k < x at hx
      linarith
  · apply v.phase.rates p.inner v.inner _ _ (fun t => (p.clock_bounds (γ t)).1) hc
    · intro t y hy
      rw [Function.comp_apply,← hy]
      rfl
    · intro x hx
      change x < h at hx
      linarith

/-- A timelike Hamiltonian trajectory cannot acquire a new endpoint
at finite affine time in a Hausdorff extension with a continuous
Ricci contraction. The spacetime charge must be nonzero. The test
charge is arbitrary, including the neutral geodesic case. -/
theorem Trajectory.endpoint {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (v : Trajectory p d T γ w K) (hq : Q ≠ 0) (hm : 0 < d.μ)
    {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
    (hy : Tendsto (F ∘ γ) (𝓝[<] T) (𝓝 y))
    {S : Y → ℝ} (hs : ContinuousAt S y) (he : ∀ z, S (F z) = p.invariant z) :
    y ∈ range F := by
  obtain ⟨_,hk,_,hv⟩ := v.separate hm.le
  exact hv.endpoint hq hm hk hF hy hs he

end Canonical

end PhyslibElectromagnetism.Curved.Kruskal
