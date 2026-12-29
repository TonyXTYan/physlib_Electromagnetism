/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.VectorHarmonic
public import PhyslibElectromagnetism.Curved.SchwarzschildWaves

/-!
# Two-sided scattering of both Maxwell parities for any azimuthal order

The radial state in SchwarzschildWaves is shared by all orders and both
parities at fixed ℓ and ω. Here its real quadratures are tied to cosine
and sine for the exp(−iωt) convention. A and B are incident at infinity
and at the past horizon. T and R propagate into the future horizon and
back towards infinity. Work with real frequencies, M > 0 and G = c = 1.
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

variable {M ω : ℝ} {l k : ℕ} {m n : Mode} {A B T R : ℂ} {x : SpaceTime 3}

/-- Two-sided scattering data with fixed time normalisation. The state
includes both C² exterior radial solutions and both complex end traces. -/
structure Harmonic (l : ℕ) (M ω : ℝ) (m n : Mode) (A B T R : ℂ) : Prop where
  state : State l M ω m n A B T R
  cosine : ∀ t, m.T t = Real.cos (ω*t)
  sine : ∀ t, n.T t = Real.sin (ω*t)

/-- Real magnetic-parity field including both radial quadratures. -/
def wave (l k : ℕ) (δ : ℝ) (m n : Mode) :=
  field (potential l k δ m) + field (potential l k δ n)

/-- Real electric-parity field with the same incident data. -/
def electricWave (M : ℝ) (l k : ℕ) (δ : ℝ) (m n : Mode) :=
  star (schwarzschild M) (wave l k δ m n)

/-- Every pair of prescribed incident amplitudes is realised. -/
theorem harmonic_exists (l : ℕ) (hM : 0 < M) (hw : 0 < ω) (A B : ℂ) :
    ∃ m n T R, Harmonic l M ω m n A B T R := by
  obtain ⟨m, n, T, R, h, a, _⟩ := maxwell_scattering l hM hw A B
  exact ⟨m, n, T, R, h, fun t => (a t).1, fun t => (a t).2⟩

private theorem oscillator {f : ℝ → ℝ} (δ : ℝ)
    (h : ∀ t, f t = Real.cos (ω*t+δ)) (t : ℝ) :
    deriv (deriv f) t = -ω^2 * f t := by
  rw [show f = (mode 1 ω δ (fun _ => (0,0))).T from funext h]
  exact harmonic _ _ _ _ _

private theorem regular_exterior (hM : 0 < M) (hr : 2*M < radius x)
    (hs : 0 < Real.sin (polar x)) : x ∈ regular (schwarzschild M) :=
  ⟨(lt_trans (by positivity : 0 < 2*M) hr).ne', (Multipole.exterior_lapse hM hr).ne', hs.ne'⟩

/-- All azimuthal phases and both parities satisfy the source-free
Maxwell equations on the regular exterior. -/
theorem Harmonic.fields (h : Harmonic l M ω m n A B T R) (hM : 0 < M)
    (k : ℕ) (δ : ℝ) (hr : 2*M < radius x) (hs : 0 < Real.sin (polar x)) :
    Vacuum (schwarzschild M) (wave l k δ m n) x ∧
      Vacuum (schwarzschild M) (electricWave M l k δ m n) x := by
  have hx := regular_exterior hM hr hs
  have d := schwarzschild_differentiableAt M hx.1
  have hm := h.state.re _ hr
  have hn := h.state.im _ hr
  have tc : ∀ t, m.T t = Real.cos (ω*t+0) := fun t => by simp [h.cosine t]
  have ts : ∀ t, n.T t = Real.cos (ω*t + -Real.pi/2) := by
    intro t
    rw [h.sine t, neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  have a := (vacuum l k δ m hm.1 hx hs d ω (oscillator 0 tc _) hm.2).1
  have b := (vacuum l k δ n hn.1 hx hs d ω (oscillator _ ts _) hn.2).1
  exact ⟨a.add b, (a.add b).star hx d.continuousAt⟩

/-- Arbitrary, independently specified amplitudes of both parities.
For each set of incidences the resulting output amplitudes are unique
and total power is conserved. -/
theorem polarised_scattering (l k : ℕ) (hM : 0 < M) (hw : 0 < ω)
    (δ η : ℝ) (A B C D : ℂ) :
    ∃ m n p q T R U V,
      Harmonic l M ω m n A B T R ∧ Harmonic l M ω p q C D U V ∧
      (∀ m' n' p' q' T' R' U' V',
        Harmonic l M ω m' n' A B T' R' → Harmonic l M ω p' q' C D U' V' →
        T = T' ∧ R = R' ∧ U = U' ∧ V = V') ∧
      (Complex.normSq T + Complex.normSq R + (Complex.normSq U + Complex.normSq V) =
        Complex.normSq A + Complex.normSq B + (Complex.normSq C + Complex.normSq D)) ∧
      ∀ x, 2*M < radius x → 0 < Real.sin (polar x) →
        Vacuum (schwarzschild M) (wave l k δ m n + electricWave M l k η p q) x := by
  obtain ⟨m,n,T,R,h⟩ := harmonic_exists l hM hw A B
  obtain ⟨p,q,U,V,g⟩ := harmonic_exists l hM hw C D
  refine ⟨m,n,p,q,T,R,U,V,h,g,?_,?_,?_⟩
  · intro m' n' p' q' T' R' U' V' a b
    have i := h.state.unique hM hw a.state
    have j := g.state.unique hM hw b.state
    exact ⟨i.1,i.2.1,j.1,j.2.1⟩
  · rw [h.state.conservation hM hw, g.state.conservation hM hw]
  · exact fun _ hr hs => (h.fields hM k δ hr hs).1.add (g.fields hM k η hr hs).2

/-- Identity with the previously constructed axisymmetric field. -/
theorem Harmonic.axisymmetric (h : Harmonic l M ω m n A B T R)
    (hr : 2*M < radius x) (hs : 0 < Real.sin (polar x)) :
    wave l 0 0 m n x = field (superpose l m n) x := by
  have a (i : Idx) := (smooth l 0 0 m (h.state.re _ hr).1 hs.ne' i).differentiableAt (by decide)
  have b (i : Idx) := (smooth l 0 0 n (h.state.im _ hr).1 hs.ne' i).differentiableAt (by decide)
  funext i j
  simp only [wave, field, curl, superpose, ← SphericalWave.axisymmetric,
    Pi.add_apply, deriv_add_at _ (a _) (b _)]
  ring

private theorem radial_fields (h : Harmonic l M ω m n A B T R) (hM : 0 < M)
    (hr : 2*M < radius x) (hs : 0 < Real.sin (polar x)) (k : ℕ) (δ : ℝ) :
    let a := (m.T (x t₀) * m.R (radius x) + n.T (x t₀) * n.R (radius x)) *
      Angular.eigen l * Angular.P l k (polar x) * Angular.phase k δ (x φ₃)
    wave l k δ m n x t₀ r₁ = 0 ∧
    wave l k δ m n x θ₂ φ₃ = a * Real.sin (polar x) ∧
    electricWave M l k δ m n x t₀ r₁ = a / radius x ^ 2 ∧
    electricWave M l k δ m n x θ₂ φ₃ = 0 := by
  intro a
  have hx := regular_exterior hM hr hs
  have dm := (h.state.re _ hr).1.differentiableAt (by decide)
  have dn := (h.state.im _ hr).1.differentiableAt (by decide)
  have e : wave l k δ m n x θ₂ φ₃ = a * Real.sin (polar x) := by
    simp [a, wave, two_form l k δ m dm hs.ne', two_form l k δ n dn hs.ne', skew, separated]
    ring
  have z : wave l k δ m n x t₀ r₁ = 0 := by
    simp [wave, two_form l k δ m dm hs.ne', two_form l k δ n dn hs.ne', skew]
  refine ⟨z, e, ?_, ?_⟩
  · change flux Radial.weight (ginvComp (schwarzschild M)) (wave l k δ m n) x θ₂ φ₃ = _
    rw [flux, raised, e, Radial.weight, ginvComp_thetatheta, ginvComp_phiphi, abs_of_pos hs]
    field_simp [hx.1]
  · change flux Radial.weight (ginvComp (schwarzschild M)) (wave l k δ m n) x t₀ r₁ = _
    rw [flux, raised, z, mul_zero, mul_zero]

/-- For unit incidence each physical order has a nonzero radial
magnetic field and a nonzero radial electric partner somewhere on every
exterior sphere. Hence neither parity is pure gauge, and the two
pointwise tensors there are linearly independent. The only excluded
phase is the identically zero azimuthal factor at k = 0. -/
theorem Harmonic.independent (h : Harmonic l M ω m n 1 0 T R) (hM : 0 < M)
    (hw : 0 < ω) (hl : 0 < l) (hk : k ≤ l)
    {δ : ℝ} (hd : k = 0 → Real.cos δ ≠ 0) {r : ℝ} (hr : 2*M < r) :
    ∃ x, radius x = r ∧ 0 < Real.sin (polar x) ∧
      wave l k δ m n x θ₂ φ₃ ≠ 0 ∧ electricWave M l k δ m n x t₀ r₁ ≠ 0 ∧
      ∀ a b : ℝ, a • wave l k δ m n x + b • electricWave M l k δ m n x = 0 →
        a = 0 ∧ b = 0 := by
  obtain ⟨θ,hθ,hp⟩ := Angular.assoc_nonzero l k hk
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ea : ∃ φ, Angular.phase k δ φ ≠ 0 := by
    by_cases h0 : k = 0
    · exact ⟨0, by simpa [Angular.phase] using hd h0⟩
    have hn : (k : ℝ) ≠ 0 := by exact_mod_cast h0
    refine ⟨-δ/k, ?_⟩
    rw [Angular.phase, mul_div_cancel₀ _ hn]
    simp
  have et : ∃ t, m.T t * m.R r + n.T t * n.R r ≠ 0 := by
    rcases (h.state.inward_current hM hw hr).2 with a | b
    · exact ⟨0, by simp [h.cosine, h.sine, a]⟩
    · refine ⟨(Real.pi/2)/ω, ?_⟩
      rw [h.cosine, h.sine, mul_div_cancel₀ _ hw.ne']
      simp [b]
  obtain ⟨φ,hφ⟩ := ea
  obtain ⟨t,ht⟩ := et
  let x : SpaceTime 3 := ⟨Sum.elim (fun _ => t) ![r, θ, φ]⟩
  obtain ⟨z,v,w,u⟩ := radial_fields h hM (x := x) hr hs k δ
  have he : Angular.eigen l ≠ 0 := by unfold Angular.eigen; positivity
  have ha := mul_ne_zero (mul_ne_zero (mul_ne_zero ht he) hp) hφ
  have hn := (lt_trans (by positivity : 0 < 2*M) hr).ne'
  have hv : wave l k δ m n x θ₂ φ₃ ≠ 0 := by rw [v]; exact mul_ne_zero ha hs.ne'
  have hw' : electricWave M l k δ m n x t₀ r₁ ≠ 0 := by
    rw [w]
    exact div_ne_zero ha (pow_ne_zero 2 hn)
  refine ⟨x, rfl, hs, hv, hw', fun a b hzero => ?_⟩
  have h₁ := congrFun (congrFun hzero θ₂) φ₃
  have h₂ := congrFun (congrFun hzero t₀) r₁
  simp [u, z, hv, hw'] at h₁ h₂
  exact ⟨h₁,h₂⟩

end PhyslibElectromagnetism.Curved.SphericalWave
