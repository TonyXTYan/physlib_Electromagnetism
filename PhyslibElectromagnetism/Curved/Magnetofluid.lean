/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Coupling

/-!
# Energy and Euler equations for an ideal magnetofluid on a curved chart

Use signature (−,+,+,+), Gaussian charge and G = c = 1. The input fluid
variables are rest-frame energy density (including rest mass), pressure
and covariant four-velocity. No symmetry of the coordinate metric is
required beyond metric symmetry itself.

The proof starts from stationary Maxwell action, local conservation of
total stress, normalisation and zero comoving electric field. We derive
both the energy equation and the projected Euler equation. Baryon
conservation and an equation of state are independent fluid data.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Magnetofluid
open GeneralRelativity SpaceTime Finset Filter Topology Gravity Plasma

/-- Four-velocity with the index raised. -/
def velocity (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3) (i : Idx) : ℝ :=
  ∑ a, C.ginvComp x i a * u x a

/-- Directional derivative of a scalar along the fluid flow. -/
def along (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (f : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ i, velocity C u x i * ∂_ i f x

/-- Expansion ∇ᵢuⁱ of the fluid in volume coordinates. -/
def expansion (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3) : ℝ :=
  (∑ i, ∂_ i (fun y => weight C y * velocity C u y i) x) / weight C x

/-- Covariant acceleration uⁱ∇ᵢuⱼ. The connection term is written using
the inverse metric as justified by `acceleration_connection`. -/
def acceleration (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (x : SpaceTime 3)
    (j : Idx) : ℝ :=
  along C u (fun y => u y j) x - work C x (fun a b => u x a * u x b) j

/-- Covariant perfect-fluid stress, excluding the electromagnetic field. -/
def matter (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : Tensor :=
  Fluid.perfect (C.gComp x) (u x) (e x) (p x)

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {u : SpaceTime 3 → Form}
  {e p : SpaceTime 3 → ℝ}

/-- The metric work correction in the acceleration is the ordinary
Levi-Civita correction for a covector. -/
theorem acceleration_connection (h : Regular C x) (j : Idx) :
    acceleration C u x j = ∑ i, velocity C u x i *
      (∂_ i (fun y => u y j) x - ∑ k, C.christoffel x k j i * u x k) := by
  unfold acceleration along
  rw [work_connection h _ (fun _ _ => mul_comm _ _)]
  simp only [mul_sub, sum_sub_distrib, velocity, ← mul_assoc, ← sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => by
    simp only [sum_mul]
    exact sum_congr rfl fun a _ => by ring

private theorem velocity_diff (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (i : Idx) :
    DifferentiableAt ℝ (fun y => velocity C u y i) x :=
  DifferentiableAt.fun_sum fun a _ => (h.diff_inv i a).mul (du a)

/-- Differentiating uⁱuᵢ = −1 gives the connection term contracted against
the velocity dyad. -/
theorem unit_derivative (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1) (j : Idx) :
    (∑ i, velocity C u x i * ∂_ j (fun y => u y i) x) =
      work C x (fun a b => u x a * u x b) j := by
  let d (a : Idx) := ∂_ j (fun y => u y a) x
  let m (i a : Idx) := ∂_ j (fun y => C.ginvComp y i a) x
  have dd (i : Idx) : ∂_ j (fun y => velocity C u y i) x =
      ∑ a, (m i a * u x a + C.ginvComp x i a * d a) := by
    unfold velocity
    rw [deriv_sum_at j (fun a y => C.ginvComp y i a * u y a) (fun a => (h.diff_inv i a).mul (du a))]
    exact sum_congr rfl fun a _ => deriv_mul_at j (h.diff_inv i a) (du a)
  have he : (fun y => ∑ i, velocity C u y i * u y i) =ᶠ[𝓝 x] fun _ => (-1 : ℝ) := hn
  have hh := deriv_congr_nhds j he
  rw [deriv_const_at, deriv_sum_at j (fun i y => velocity C u y i * u y i)
    (fun i => (velocity_diff h du i).mul (du i))] at hh
  have a : (∑ i, ∂_ j (fun y => velocity C u y i) x * u x i) =
      (∑ i, ∑ a, m i a * (u x i * u x a)) + ∑ i, velocity C u x i * d i := by
    simp only [dd]
    simp only [velocity, sum_mul, add_mul, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
        rw [C.ginvComp_symm h.mem k i]; ring
  simp only [deriv_mul_at j (velocity_diff h du _) (du _), sum_add_distrib] at hh
  rw [a] at hh
  unfold work
  unfold m d at hh
  linarith only [hh]

/-- Four-acceleration is orthogonal to a unit timelike flow. -/
theorem orthogonal (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1) :
    ∑ j, velocity C u x j * acceleration C u x j = 0 := by
  simp only [acceleration, along, ← unit_derivative h du hn, mul_sub, mul_sum, sum_sub_distrib]
  rw [sub_eq_zero, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring


/-- Product rule for a scalar transported by the densitised velocity. -/
theorem transport (h : Regular C x) (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    {f : SpaceTime 3 → ℝ} (df : DifferentiableAt ℝ f x) :
    (∑ i, ∂_ i (fun y => weight C y * velocity C u y i * f y) x) =
      weight C x * (expansion C u x * f x + along C u f x) := by
  have hw := h.positive.ne'
  have a (i : Idx) := deriv_mul_at (f := fun y => weight C y * velocity C u y i) i (h.diff_weight.mul (velocity_diff h du i)) df
  simp only [a, sum_add_distrib, ← sum_mul]
  unfold expansion along
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw]
  simp only [mul_sum, mul_assoc]

private theorem component (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (e p : SpaceTime 3 → ℝ) (i j : Idx) {y : SpaceTime 3} (hy : y ∈ C.domain) :
    stressDensity C (matter C u e p) y i j =
      weight C y * velocity C u y i * ((e y + p y) * u y j) +
        (if i = j then weight C y * p y else 0) := by
  have hc : (if i = j then weight C y * p y else 0) =
      weight C y * p y * ∑ k, C.ginvComp y i k * C.gComp y k j := by
    rw [C.sum_ginv_mul_g hy]
    split <;> simp
  rw [hc]
  simp only [stressDensity, matter, Fluid.perfect, velocity, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

private theorem divergence_matter (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (de : DifferentiableAt ℝ e x)
    (dp : DifferentiableAt ℝ p x) (j : Idx) :
    divergence (stressDensity C (matter C u e p)) x j =
      weight C x * (expansion C u x * ((e x + p x) * u x j) +
        along C u (fun y => (e y + p y) * u y j) x) +
      (∂_ j (weight C) x * p x + weight C x * ∂_ j p x) := by
  let f (y : SpaceTime 3) := (e y + p y) * u y j
  let a (i : Idx) (y : SpaceTime 3) := weight C y * velocity C u y i * f y
  have df : DifferentiableAt ℝ f x := (de.add dp).mul (du j)
  have da (i : Idx) : DifferentiableAt ℝ (a i) x :=
    (h.diff_weight.mul (velocity_diff h du i)).mul df
  have d (i : Idx) :
      ∂_ i (fun y => stressDensity C (matter C u e p) y i j) x = ∂_ i (a i) x +
        (if i = j then ∂_ j (fun y => weight C y * p y) x else 0) := by
    have he : (fun y => stressDensity C (matter C u e p) y i j) =ᶠ[𝓝 x]
        fun y => a i y + if i = j then weight C y * p y else 0 :=
      Filter.eventually_of_mem h.interior fun _ hy => component C u e p i j hy
    rw [deriv_congr_nhds i he]
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      exact deriv_add_at j (da j) (h.diff_weight.mul dp)
    · simp [hij]
  unfold divergence
  simp only [d, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, deriv_mul_at j h.diff_weight dp]
  rw [← transport h du df]

private theorem work_matter (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (e p : SpaceTime 3 → ℝ) (x : SpaceTime 3) (j : Idx) :
    work C x (matter C u e p x) j = (e x + p x) * work C x (fun a b => u x a * u x b) j +
      p x * work C x (C.gComp x) j := by
  simp only [matter, Fluid.perfect, work, mul_add, sum_add_distrib, ← mul_div_assoc, mul_neg]
  simp only [mul_sum]
  have r (i k : Idx) : ∂_ j (fun y => C.ginvComp y i k) x * ((e x + p x) * u x i * u x k) =
      (e x + p x) * (∂_ j (fun y => C.ginvComp y i k) x * (u x i * u x k)) := by ring
  have s (i k : Idx) : ∂_ j (fun y => C.ginvComp y i k) x * (p x * C.gComp x i k) =
      p x * (∂_ j (fun y => C.ginvComp y i k) x * C.gComp x i k) := by ring
  simp only [r, s]
  ring

private theorem along_flux (C : CoordinateMetric 3) (u : SpaceTime 3 → Form)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (de : DifferentiableAt ℝ e x)
    (dp : DifferentiableAt ℝ p x) (j : Idx) :
    along C u (fun y => (e y + p y) * u y j) x =
      (along C u e x + along C u p x) * u x j + (e x + p x) * along C u (fun y => u y j) x := by
  simp only [along, ← sum_add_distrib, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [deriv_mul_at (f := fun y => e y + p y) i (de.add dp) (du j), deriv_add_at i de dp]; ring

/-- Energy equation residual in the fluid frame. -/
def energy (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  along C u e x + (e x + p x) * expansion C u x

/-- Enthalpy times acceleration plus the rest-space pressure gradient. -/
def euler (C : CoordinateMetric 3) (u : SpaceTime 3 → Form) (e p : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (j : Idx) : ℝ :=
  (e x + p x) * acceleration C u x j + ∂_ j p x + u x j * along C u p x

/-- The complete covariant divergence of the perfect-fluid stress
separates into a spatial component and a component along the flow. -/
theorem split_transfer (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (de : DifferentiableAt ℝ e x)
    (dp : DifferentiableAt ℝ p x) (j : Idx) :
    transfer C (matter C u e p) x j =
      weight C x * (euler C u e p x j + u x j * energy C u e p x) := by
  unfold transfer
  rw [divergence_matter h du de dp, along_flux C u du de dp, work_matter, ← volume_work h]
  unfold euler acceleration energy
  ring


/-- The Euler left side is spatial with respect to the flow. -/
theorem euler_spatial (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1) (e p : SpaceTime 3 → ℝ) :
    ∑ j, velocity C u x j * euler C u e p x j = 0 := by
  have a (j : Idx) : velocity C u x j * euler C u e p x j =
      (e x + p x) * (velocity C u x j * acceleration C u x j) +
      velocity C u x j * ∂_ j p x + (velocity C u x j * u x j) * along C u p x := by
    unfold euler
    ring
  simp only [a, sum_add_distrib, ← sum_mul, ← mul_sum]
  rw [orthogonal h du hn, hn.self_of_nhds]
  unfold along
  ring

/-- A Lorentz force with a possible comoving electric field. The time
projection is the negative of the power contraction for signature −+++. -/
theorem energy_transfer (h : Regular C x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1)
    (de : DifferentiableAt ℝ e x) (dp : DifferentiableAt ℝ p x)
    {f : Form} (hb : ∀ j, transfer C (matter C u e p) x j = weight C x * f j) :
    energy C u e p x = -(∑ j, velocity C u x j * f j) := by
  have a (j : Idx) : f j = euler C u e p x j + u x j * energy C u e p x := by
    apply mul_left_cancel₀ h.positive.ne'
    exact (hb j).symm.trans (split_transfer h du de dp j)
  simp only [a, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
  rw [euler_spatial h du hn, hn.self_of_nhds]
  ring

/-- For an ideal fluid, total stress conservation is equivalent to both
the unheated energy equation and the forced spatial Euler equation.
All metric derivatives and pressure projection terms are included. -/
theorem conserved_iff_dynamics {A J : SpaceTime 3 → Form} {U : Set (SpaceTime 3)}
    (h : Regular C x) (hr : RegularAction U (weight C) C.ginvComp (field A) J)
    (ha : stationary U (weight C) C.ginvComp (field A) J)
    (hx : x ∈ U) (hd : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x)
    (du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x)
    (hn : ∀ᶠ y in 𝓝 x, ∑ i, velocity C u y i * u y i = -1)
    (de : DifferentiableAt ℝ e x) (dp : DifferentiableAt ℝ p x)
    (hi : force (field A x) (velocity C u x) = 0) :
    conserved C (matter C u e p) (field A) x ↔
      energy C u e p x = 0 ∧ ∀ j, euler C u e p x j = force (field A x) (J x) j := by
  rw [conserved_iff h hr ha hx hd]
  constructor
  · intro hb
    have hz := energy_transfer h du hn de dp hb
    rw [Fluid.no_heating (field_skew A x) hi, neg_zero] at hz
    refine ⟨hz, fun j => ?_⟩
    have a := hb j
    rw [split_transfer h du de dp, hz, mul_zero, add_zero] at a
    exact mul_left_cancel₀ h.positive.ne' a
  · rintro ⟨hz, he⟩ j
    rw [split_transfer h du de dp, hz, he, mul_zero, add_zero]


end PhyslibElectromagnetism.Curved.Magnetofluid
