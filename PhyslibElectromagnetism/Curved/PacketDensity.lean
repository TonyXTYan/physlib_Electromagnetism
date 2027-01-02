/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.InfiniteWaves

/-!
# Approximation in radial power

Normal convergence of the field series can be obtained while keeping
any chosen finite subset of an input fixed and attenuating the other
channels. The resulting classical Maxwell packets are dense in radial
power, and determine the unitary scattering map by continuity. This
does not assert convergence of fields for every square-summable input.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open GeneralRelativity.Metrics.Spherical SpaceTime Filter Topology
local notation "t₀" => (Sum.inl 0 : Idx)
local notation "r₁" => (Sum.inr 0 : Idx)
local notation "θ₂" => (Sum.inr 1 : Idx)
local notation "φ₃" => (Sum.inr 2 : Idx)
open Scattering

variable {M : ℝ}

/-- Approximate arbitrary square-summable input and output traces by
those of classically convergent packets. The data on any prescribed
finite set are retained exactly. Every other channel is multiplied by
a strictly positive real number at most one, preserving its phase. -/
theorem packet_approximation (c : ℕ → Channel) (hM : 0 < M) (a : PowerSpace ℕ) :
    ∃ b : Finset ℕ → PowerSpace ℕ,
      Tendsto b atTop (𝓝 a) ∧
      Tendsto (fun s => scattering c hM (b s)) atTop (𝓝 (scattering c hM a)) ∧
      ∀ s, (∃ m n, Packet c hM (b s) m n) ∧
        (∀ i ∈ s, b s i = a i) ∧ (∀ i, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ b s i = t • a i) := by
  choose m n h using fun i => (c i).realise hM (a i)
  have hd : FirstOrder (exteriorChart M) (modes c M m n) :=
    fun i _ hx => (c i).firstOrder hM (h i).1 hx
  obtain ⟨w,hw,hn⟩ := normal_weights (isOpen_exteriorChart M) hd
  have hw' (i : ℕ) : w i ≤ 1 :=
    (hw i).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hmem : Memℓp (fun i => w i • a i) 2 := by
    apply (lp.memℓp a).mono'
    intro i
    rw [norm_smul, Real.norm_of_nonneg (hw i).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw' i)
  let d : PowerSpace ℕ := ⟨fun i => w i • a i, hmem⟩
  let b (s : Finset ℕ) : PowerSpace ℕ := d + ∑ i ∈ s, lp.single 2 i ((a-d) i)
  have hb : Tendsto b atTop (𝓝 a) := by
    have f := lp.hasSum_single (by norm_num) (a-d)
    rw [HasSum, SummationFilter.unconditional_filter] at f
    have g := f.const_add d
    rw [add_sub_cancel] at g
    exact g
  refine ⟨b,hb,((scattering c hM).continuous.tendsto a).comp hb,fun s => ?_⟩
  let u (i : ℕ) := if i ∈ s then 1 else w i
  have e (i : ℕ) : b s i = u i • a i := by
    simp only [b, lp.coeFn_add, lp.coeFn_sum, lp.coeFn_single, Pi.add_apply,
      Finset.sum_apply, Finset.sum_pi_single]
    by_cases hi : i ∈ s
    · simp [hi,u]
    · simp only [u,ite_eq_right hi,add_zero]
      rfl
  have he : ∀ᶠ i in atTop, ‖u i‖ ≤ w i := by
    have hs : ∀ᶠ i in atTop, i ∉ s := by
      rw [← Nat.cofinite_eq_atTop]
      change (↑s : Set ℕ)ᶜ ∈ cofinite
      rw [mem_cofinite, compl_compl]
      exact s.finite_toSet
    filter_upwards [hs] with i hi
    simp only [u, ite_eq_right hi, Real.norm_of_nonneg (hw i).1.le, le_refl]
  obtain ⟨p,q,hp,_⟩ := scaled_packet (fun i => a i) h u (hn u he) (b s) e
  refine ⟨⟨p,q,hp⟩,fun i hi => ?_,fun i => ⟨u i,?_,?_,e i⟩⟩
  · simp only [e,u,ite_eq_left hi,one_smul]
  · unfold u
    split_ifs
    · exact one_pos
    · exact (hw i).1
  · unfold u
    split_ifs
    · exact le_rfl
    · exact hw' i

/-- Density in the input norm of the two-ended radial power space. -/
theorem packet_dense (c : ℕ → Channel) (hM : 0 < M) :
    Dense {a | ∃ m n, Packet c hM a m n} := by
  intro a
  obtain ⟨b,hb,_,h⟩ := packet_approximation c hM a
  exact mem_closure_of_tendsto hb (Eventually.of_forall fun s => (h s).1)

/-- Any continuous rule that agrees with the outgoing radial traces
of all classical packets agrees everywhere with the unitary scattering
operator. No linearity assumption on the competing rule is needed. -/
theorem scattering_unique (c : ℕ → Channel) (hM : 0 < M)
    (G : PowerSpace ℕ → PowerSpace ℕ) (hG : Continuous G)
    (ht : ∀ a m n, Packet c hM a m n → ∀ i,
      Interaction.ports (m i) (n i) M (c i).frequency (𝓝[>] (2*M)) (G a i 1) (a i 1) ∧
      Interaction.ports (m i) (n i) M (c i).frequency atTop (a i 0) (G a i 0)) :
    G = scattering c hM := by
  funext a
  obtain ⟨b,hb,hout,h⟩ := packet_approximation c hM a
  have e (s : Finset ℕ) : G (b s) = scattering c hM (b s) := by
    obtain ⟨m,n,hp⟩ := (h s).1
    apply lp.ext
    funext i
    have t := (hp.traces i).state
    have g := ht _ _ _ hp i
    have r := t.unique hM (c i).positive ⟨t.re,t.im,g.1,g.2⟩
    apply PiLp.ext
    intro j
    fin_cases j
    · exact r.2.1.symm
    · exact r.1.symm
  exact tendsto_nhds_unique ((hG.tendsto a).comp hb)
    (hout.congr' (Eventually.of_forall fun s => (e s).symm))

end PhyslibElectromagnetism.Curved.SphericalWave
