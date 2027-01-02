/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.FrequencySpace

/-!
# Continuous-frequency realisation by exterior Maxwell modes

The transfer columns determine both demodulated radial data at each
radius. The formula is jointly continuous in the two incident waves
and positive frequency, hence measurable even for L² inputs. Its
limits at both radial ends are the physical incident and outgoing
amplitudes. All fields here are frequency-domain fields.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SphericalWave
open Scattering Interaction Set Filter Topology
open scoped NNReal

open MeasureTheory

variable {M ω r : ℝ} {l : ℕ} {m n : Mode} {μ : Measure Frequency}

/-- Assemble two complex amplitudes in a Euclidean port vector. -/
def pack (a b : ℂ) : Ports := WithLp.toLp 2 ![a,b]

/-- The two components have the usual sum of powers. -/
theorem pack_sq (a b : ℂ) : ‖pack a b‖^2 = Complex.normSq a + Complex.normSq b := by
  simp [pack, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

/-- Continuity of the two-component assembly. -/
theorem pack_continuous : Continuous (fun z : ℂ × ℂ => pack z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (f := fun z : ℂ × ℂ => ![z.1,z.2])
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The travelling amplitudes of a pair of real quadratures. -/
def travelling (x y : ℝ × ℝ) := pack (inward x y) (outward x y)

private theorem mk_cont {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a,g a⟩ : ℂ)) := by
  have e : (fun a => (⟨f a,g a⟩ : ℂ)) = fun a => (f a : ℂ) + g a * Complex.I :=
    funext fun a => (Complex.re_add_im ⟨f a,g a⟩).symm
  rw [e]
  fun_prop

/-- Continuity of the change between the two radial descriptions. -/
theorem travelling_continuous :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => travelling p.1 p.2) := by
  unfold travelling inward outward
  apply pack_continuous.comp (f := fun p => (_, _))
  apply Continuous.prodMk <;> apply mk_cont <;> fun_prop

/-- Local amplitudes using the actual field and its tortoise momentum. -/
def radialPorts (m n : Mode) (M ω r : ℝ) :=
  travelling (data m M ω r) (data n M ω r)

/-- The original trace condition gives strong convergence of the
two travelling amplitudes at an individual frequency. -/
theorem radial_limit {A B : ℂ} {F : Filter ℝ} (h : ports m n M ω F A B) :
    Tendsto (radialPorts m n M ω) F (𝓝 (pack A B)) := by
  have e : travelling (realData A B) (imagData A B) = pack A B := by
    rw [travelling,(amplitudes _ _).1,(amplitudes _ _).2]
  rw [← e]
  exact (travelling_continuous.tendsto _).comp (Tendsto.prodMk_nhds h.1 h.2)

variable (l : ℕ) (hM : 0 < M)

/-- Local port amplitudes from the two transfer columns. -/
def propagate (w : Frequency) (v : Ports) (r : ℝ) : Ports :=
  let p := flow l hM w (1,0) (compact M r)
  let q := flow l hM w (0,1) (compact M r)
  let T := fibre l hM w v 1
  travelling (combine p q (realData T (v 1))) (combine p q (imagData T (v 1)))

/-- The local formula agrees with every harmonic solution having
these incident data throughout the regular exterior. -/
theorem propagate_eq {w : Frequency} {v : Ports}
    (h : Harmonic l M w m n (v 0) (v 1) (fibre l hM w v 1) (fibre l hM w v 0))
    (hr : 2*M < r) :
    propagate l hM w v r = radialPorts m n M w r := by
  let P := frequencyFrame l hM w
  have s := h.state
  have a := tendsto_nhds_unique (P.traces hM s.re).1 s.horizon.1
  have b := tendsto_nhds_unique (P.traces hM s.im).1 s.horizon.2
  have p : data P.left M w r = flow l hM w (1,0) (compact M r) :=
    (flow_spec l hM w (1,0)).data_eq hM w.property 0 hr
  have q : data P.right M w r = flow l hM w (0,1) (compact M r) :=
    (flow_spec l hM w (0,1)).data_eq hM w.property 0 hr
  rw [radialPorts,P.expansion hM s.re hr,P.expansion hM s.im hr,a,b,p,q]
  rfl

/-- Continuous dependence on the spectral data at every fixed
exterior event. -/
theorem propagate_continuous (hr : 2*M < r) :
    Continuous (fun p : Frequency × Ports => propagate l hM p.1 p.2 r) := by
  have hz : compact M r ∈ RadialInterval := Ioo_subset_Icc_self (compact_mem hr)
  have a := (flow_continuous l hM (1,0) hz).comp (continuous_fst (Y := Ports))
  have b := (flow_continuous l hM (0,1) hz).comp (continuous_fst (Y := Ports))
  have t := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp (fibre_continuous l hM)
  have i := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp
    (continuous_snd (X := Frequency))
  have c : Continuous (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ × ℂ =>
      (combine z.1.1 z.1.2 (realData z.2.1 z.2.2),
       combine z.1.1 z.1.2 (imagData z.2.1 z.2.2))) := by
    unfold combine realData imagData
    fun_prop
  exact travelling_continuous.comp (c.comp ((a.prodMk b).prodMk (t.prodMk i)))

/-- Compose a continuous observation of frequency and ports with
a square-integrable spectrum. -/
theorem observe {E : Type} [TopologicalSpace E] {f : Frequency × Ports → E}
    (hf : Continuous f) (a : Spectrum μ) :
    AEStronglyMeasurable (fun w => f (w,a w)) μ :=
  hf.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp a).aestronglyMeasurable)

/-- Measurability of the actual port coefficients at any fixed
exterior radius. -/
theorem propagate_measurable (a : Spectrum μ) (hr : 2*M < r) :
    AEStronglyMeasurable (fun w => propagate l hM w (a w) r) μ :=
  observe (propagate_continuous l hM hr) a

/-- The two quadratures are realised for every input at every
frequency, including values chosen on a null set. -/
theorem fibre_solution (w : Frequency) (v : Ports) :
    ∃ m n, Harmonic l M w m n (v 0) (v 1) (fibre l hM w v 1) (fibre l hM w v 0) := by
  obtain ⟨p,q,h⟩ := (frequencyFrame l hM w).construct hM w.property (v 0) (v 1)
  refine ⟨_,_,h, fun t => ?_,fun t => ?_⟩
  · change Real.cos (w.val*t+0) = _
    rw [add_zero]
  · change Real.cos (w.val*t + -Real.pi/2) = _
    rw [neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]

open GeneralRelativity.Metrics.Spherical

/-- Realisation of arbitrary square-integrable spectra by radial
solutions with measurable travelling amplitudes, both output traces
and both vacuum Maxwell parities for every angular order. -/
theorem spectral_realisation (a : Spectrum μ) :
    ∃ m n : Frequency → Mode,
      (∀ᵐ w : Frequency ∂μ, Harmonic l M w (m w) (n w) (a w 0) (a w 1)
        (spectralScattering l hM μ a w 1) (spectralScattering l hM μ a w 0)) ∧
      (∀ r, 2*M < r → AEStronglyMeasurable
        (fun w : Frequency => radialPorts (m w) (n w) M w r) μ) ∧
      ∀ (w : Frequency) (k : ℕ) (δ : ℝ) (x : SpaceTime 3), 2*M < radius x →
        0 < Real.sin (polar x) →
        Vacuum (schwarzschild M) (wave l k δ (m w) (n w)) x ∧
        Vacuum (schwarzschild M) (electricWave M l k δ (m w) (n w)) x := by
  choose m n hs using fun w => fibre_solution l hM w (a w)
  refine ⟨m,n,?_,?_,fun w k δ _ hr ht => (hs w).fields hM k δ hr ht⟩
  · filter_upwards [spectral_formula l hM a] with w hw
    rw [hw]
    exact hs w
  · intro r hr
    apply (propagate_measurable l hM a hr).congr
    exact Eventually.of_forall fun w => propagate_eq l hM (hs w) hr

end PhyslibElectromagnetism.Curved.SphericalWave
