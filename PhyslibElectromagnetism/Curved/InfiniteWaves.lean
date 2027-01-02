/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.SpectralField
public import PhyslibElectromagnetism.Curved.ScaledWaves

/-!
# Infinite Schwarzschild Maxwell packets

For every countable list of physical channels construct incident
amplitudes from infinity, positive in every channel. Their scattering
traces lie in the radial power space. The sum of the actual two-forms
converges throughout the regular exterior, solves both vacuum laws
and is nonzero somewhere on a prescribed exterior sphere.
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

variable {M : ℝ} {m n : ℕ → Mode} {c : ℕ → Channel} {hM : 0 < M}

/-- Family of two-forms associated to a sequence of quadrature pairs. -/
def modes (c : ℕ → Channel) (M : ℝ) (m n : ℕ → Mode) (i : ℕ) :=
  (c i).field M (m i) (n i)

/-- Each term has genuine scattering traces in its channel. The
series itself is locally normally convergent and solves both Maxwell
equations at every event of the chart. -/
structure Packet (c : ℕ → Channel) (hM : 0 < M) (a : PowerSpace ℕ) (m n : ℕ → Mode) : Prop where
  traces : ∀ i, Harmonic (c i).degree M (c i).frequency (m i) (n i)
    (a i 0) (a i 1) (scattering c hM a i 1) (scattering c hM a i 0)
  normal : LocallyNormal (exteriorChart M) (modes c M m n)
  vacuum : ∀ x ∈ exteriorChart M, Vacuum (schwarzschild M) (series (modes c M m n)) x

/-- Realise the same rescaling at the level of incident data, radial
solutions, asymptotic traces and the summed Maxwell field. -/
theorem scaled_packet (v : ℕ → Ports)
    (h : ∀ i, Harmonic (c i).degree M (c i).frequency (m i) (n i)
      (v i 0) (v i 1) ((c i).operator hM (v i) 1) ((c i).operator hM (v i) 0) ∧
      ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
        Vacuum (schwarzschild M) ((c i).field M (m i) (n i)) x)
    (w : ℕ → ℝ) (hn : LocallyNormal (exteriorChart M) (fun i => w i • modes c M m n i))
    (a : PowerSpace ℕ) (ha : ∀ i, a i = w i • v i) :
    ∃ p q : ℕ → Mode, Packet c hM a p q ∧ modes c M p q = (fun i => w i • modes c M m n i) := by
  let p (i : ℕ) := scaled (w i) (m i)
  let q (i : ℕ) := scaled (w i) (n i)
  have e : modes c M p q = (fun i => w i • modes c M m n i) :=
    funext fun i => (c i).scale (w i) M (m i) (n i)
  refine ⟨p,q,⟨?_,e.symm ▸ hn,?_⟩,e⟩
  · intro i
    have hs := (h i).1.scale (w i)
    have t : Harmonic (c i).degree M (c i).frequency (p i) (q i)
        (a i 0) (a i 1) (w i • ((c i).operator hM (v i) 1)) (w i • ((c i).operator hM (v i) 0)) := by
      rw [ha]
      exact hs
    obtain ⟨e₀,e₁⟩ := (c i).traces hM (v := a i) t.state
    change Harmonic _ _ _ _ _ _ _ ((c i).operator hM (a i) 1) ((c i).operator hM (a i) 0)
    rw [e₀,e₁]
    exact t
  · rw [e]
    exact fun _ hx => hn.reconstruct hM (fun i y hy =>
      ((h i).2 y hy.1 hy.2).scale (w i)) hx

private def unitWave : Ports := WithLp.toLp 2 ![1,0]

private theorem power_input {w : ℕ → ℝ} (hw : ∀ᶠ n in atTop, ‖w n‖ ≤ (1/2 : ℝ)^n) :
    Memℓp (fun i => w i • unitWave) 2 := by
  have hu : ‖unitWave‖ = 1 := by
    simp [unitWave, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h : Memℓp (fun i => w i • unitWave) 1 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul, hu, mul_one]
    apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    simpa [Nat.cofinite_eq_atTop] using hw
  exact h.of_exponent_ge (by norm_num)

private theorem sample (c : Channel) {m n : Mode} {T R : ℂ}
    (h : Harmonic c.degree M c.frequency m n 1 0 T R)
    (hM : 0 < M) {r : ℝ} (hr : 2*M < r) :
    ∃ x ∈ exteriorChart M, radius x = r ∧ ∃ i j, c.field M m n x i j ≠ 0 := by
  obtain ⟨x,e,hs,hb,he,_⟩ :=
    h.independent hM c.positive c.degree_pos c.allowed c.admissible hr
  refine ⟨x,⟨e.symm ▸ hr,hs⟩,e,?_⟩
  unfold Channel.field
  split_ifs
  · exact ⟨t₀,r₁,he⟩
  · exact ⟨θ₂,φ₃,hb⟩

/-- Genuine infinite packets for arbitrary lists of channels. All
incident amplitudes at infinity are strictly positive, all incident
amplitudes at the past horizon vanish, and there is a nonzero field
component somewhere on the chosen sphere. -/
theorem infinite_packet (c : ℕ → Channel) (hM : 0 < M) {r : ℝ} (hr : 2*M < r) :
    ∃ (a : PowerSpace ℕ) (p q : ℕ → Mode), Packet c hM a p q ∧
      (∀ i, ∃ b : ℝ, 0 < b ∧ a i 0 = (b : ℂ) ∧ a i 1 = 0) ∧
      ∃ x ∈ exteriorChart M, radius x = r ∧ ∃ i j, series (modes c M p q) x i j ≠ 0 := by
  choose m n h using fun i => (c i).realise hM unitWave
  have hd : FirstOrder (exteriorChart M) (modes c M m n) :=
    fun i _ hx => (c i).firstOrder hM (h i).1 hx
  obtain ⟨x,hx,e,i,j,hz⟩ := sample (c 0) (h 0).1 hM hr
  obtain ⟨w,hw,hg,hn,hne⟩ := nonzero_series (isOpen_exteriorChart M) hd hx (i := i) (j := j) hz
  let a : PowerSpace ℕ := ⟨fun i => w i • unitWave,power_input hg⟩
  obtain ⟨p,q,hp,he⟩ := scaled_packet (fun _ => unitWave) h w hn a (fun _ => rfl)
  refine ⟨a,p,q,hp,fun i => ⟨w i,hw i,?_,?_⟩,x,hx,e,i,j,?_⟩
  · change w i • (1 : ℂ) = _
    rw [Complex.real_smul,mul_one]
  · exact smul_zero (w i)
  · rw [he]
    exact hne

end PhyslibElectromagnetism.Curved.SphericalWave
