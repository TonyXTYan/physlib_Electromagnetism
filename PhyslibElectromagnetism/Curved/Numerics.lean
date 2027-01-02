/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Evolution
public import PhyslibElectromagnetism.Volume.Yee
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# Weighted staggered evolution on static diagonal metrics

Take the conventions of `Curved.Slice`. For a static orthogonal chart
ds² = −α²dt² + ∑ hᵢ²(dxⁱ)², the same positive multiplier converts D to E
and B to H at a given point. No spatial constancy is required. At staggered
locations allow different square-root weight operators on the two grids.
The curl and its transpose include the coordinate time step. They must be
adjoint for the actual boundary closure.

The error estimate compares any two histories, including a numerical
solution and samples of a continuum solution. Both can include sources.
Their increment mismatch includes all consistency and boundary errors.
The bound uses a strict uniform Courant margin and controls the weighted
fields. It does not assert consistency of arbitrary grid closures.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Curved.Numerics
open Slice

/-- Contravariant components of an orthogonal metric, lapse α and spatial
scale factors h. -/
def inverse (α : ℝ) (h : Fin 3 → ℝ) (i j : Idx) : ℝ :=
  if j = i then Sum.elim (fun _ => -(α^2)⁻¹) (fun k => (h k ^ 2)⁻¹) i else 0

/-- Spatial multiplier from a flux density to its corresponding covector. -/
def weight (α : ℝ) (h : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  α * h i ^ 2 / (h 0 * h 1 * h 2)

/-- The coordinate weight is positive throughout the regular static chart. -/
theorem weight_pos {α : ℝ} {h : Fin 3 → ℝ} (ha : 0 < α) (hh : ∀ i, 0 < h i) (i : Fin 3) :
    0 < weight α h i :=
  div_pos (mul_pos ha (sq_pos_of_pos (hh i))) (mul_pos (mul_pos (hh 0) (hh 1)) (hh 2))

private theorem diagonal (α : ℝ) (h : Fin 3 → ℝ) (F : Tensor) (i j : Idx) :
    raise (inverse α h) F i j = inverse α h i i * inverse α h j j * F i j := by
  simp [raise, inverse, ite_mul, mul_ite]

/-- At any event with these metric data, raising both indices and
multiplying by the volume density yields Eᵢ = cᵢ Dⁱ, Hᵢ = cᵢ Bⁱ
(no sum). For example α = hᵢ = 1 gives the vacuum Cartesian law. -/
theorem constitutive {α : ℝ} {h : Fin 3 → ℝ} {w : SpaceTime 3 → ℝ}
    {gi F : SpaceTime 3 → Tensor} {x : SpaceTime 3}
    (ha : 0 < α) (hh : ∀ i, 0 < h i) (hs : ∀ i j, F x i j = -F x j i)
    (hg : gi x = inverse α h) (hw : w x = α * (h 0 * h 1 * h 2)) (i : Fin 3) :
    electric F i x = weight α h i * displacement (flux w gi F) i x ∧
    axial (flux w gi F) i x = weight α h i * axial F i x := by
  have hp : h 0 * h 1 * h 2 = h i * h (i+1) * h (i+2) := by
    fin_cases i <;> simp <;> ring
  have hi := hh i
  have hj := hh (i+1)
  have hk := hh (i+2)
  constructor
  · rw [electric, displacement, flux, hw, hg, diagonal, hs time (space i)]
    simp only [inverse, ite_true, time, space, Sum.elim_inl, Sum.elim_inr, weight, hp]
    field_simp
  · rw [axial, axial, flux, hw, hg, diagonal]
    simp only [inverse, ite_true, space, Sum.elim_inr, weight, hp]
    field_simp

open scoped InnerProductSpace

/-- Static square-root constitutive weights R and S, and the integrated
electric curl C with magnetic adjoint Q. For a diagonal chart use
pointwise multiplication by √cᵢ on the respective staggered grids.
The zero curl and matched real scalar couplings are admissible. -/
structure Scheme (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  R : X →ₗ[ℝ] X
  S : Y →ₗ[ℝ] Y
  C : X →ₗ[ℝ] Y
  Q : Y →ₗ[ℝ] X
  rSymm : ∀ x z, ⟪R x, z⟫_ℝ = ⟪x, R z⟫_ℝ
  sSymm : ∀ y z, ⟪S y, z⟫_ℝ = ⟪y, S z⟫_ℝ
  adjoint : ∀ x y, ⟪C x, y⟫_ℝ = ⟪x, Q y⟫_ℝ

namespace Scheme
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (W : Scheme X Y)

/-- The curl seen by the weighted fields. -/
def scaled (x : X) : Y := W.S (W.C (W.R x))

/-- Electric increment beyond the homogeneous update D' = D + Q S² B'. -/
def amp (d d' : X) (b' : Y) : X := d' - d - W.Q (W.S (W.S b'))

/-- Magnetic increment beyond the homogeneous update B' = B − C R² D. -/
def far (d : X) (b b' : Y) : Y := b' - b + W.C (W.R (W.R d))

/-- The increments of an error history are the differences of the two
sets of increments, so common driving sources cancel. -/
theorem increments_sub (d d' u u' : X) (b b' v v' : Y) :
    W.amp (d-u) (d'-u') (b'-v') = W.amp d d' b' - W.amp u u' v' ∧
    W.far (d-u) (b-v) (b'-v') = W.far d b b' - W.far u v v' := by
  constructor <;> simp only [amp, far, map_sub] <;> abel

/-- Modified staggered energy of the coordinate densities. -/
def energy (d : X) (b : Y) : ℝ := Yee.energy W.scaled (W.R d) (W.S b)

/-- The weighted curl pair inherits adjointness from the bare grid curl
and symmetric weights. -/
theorem adj (x : X) (y : Y) : ⟪W.scaled x, y⟫_ℝ = ⟪x, W.R (W.Q (W.S y))⟫_ℝ := by
  rw [scaled, W.sSymm, W.adjoint, W.rSymm]

/-- Exact balance for arbitrary forcing. This also applies to the
difference between computed and reference fields. -/
theorem work (d d' : X) (b b' : Y) :
    W.energy d' b' - W.energy d b =
      ⟪W.R d' + W.R d, W.R (W.amp d d' b')⟫_ℝ +
      ⟪W.S b' + W.S b, W.S (W.far d b b')⟫_ℝ := by
  apply Yee.work W.scaled (fun y => W.R (W.Q (W.S y))) W.adj
  · simp [far, scaled]
  · simp [amp]

/-- Modified energy norm divided by the square root of the CFL margin. -/
def radius (s : ℝ) (d : X) (b : Y) : ℝ := Real.sqrt (W.energy d b / (1-s/2))

variable {s : ℝ} (hs : 0 ≤ s) (hc : s < 2) (bound : ∀ x, ‖W.scaled x‖ ≤ s * ‖x‖)
include hs hc bound

private theorem control (d : X) (b : Y) :
    W.energy d b = (1-s/2) * W.radius s d b ^ 2 ∧
    ‖W.R d‖ ≤ W.radius s d b ∧ ‖W.S b‖ ≤ W.radius s d b := by
  have h : 0 < 1-s/2 := by linarith
  have k : (1-s/2) * (‖W.R d‖^2 + ‖W.S b‖^2) ≤ W.energy d b :=
    Yee.coercive _ s hs bound _ _
  have h₀ : 0 ≤ W.energy d b := (mul_nonneg h.le (by positivity)).trans k
  have e : W.radius s d b ^ 2 = W.energy d b / (1-s/2) :=
    Real.sq_sqrt (div_nonneg h₀ h.le)
  have l := (le_div_iff₀' h).mpr k
  rw [← e] at l
  have r : 0 ≤ W.radius s d b := Real.sqrt_nonneg _
  exact ⟨by rw [e, mul_div_cancel₀ _ h.ne'],
    by nlinarith only [l, r, sq_nonneg ‖W.S b‖],
    by nlinarith only [l, r, sq_nonneg ‖W.R d‖]⟩

/-- One staggered step adds at most the weighted residual divided by
the CFL margin to the error radius. The estimate includes zero energy. -/
theorem step (d d' : X) (b b' : Y) :
    (1-s/2) * W.radius s d' b' ≤ (1-s/2) * W.radius s d b +
      (‖W.R (W.amp d d' b')‖ + ‖W.S (W.far d b b')‖) := by
  obtain ⟨e, x, y⟩ := W.control hs hc bound d b
  obtain ⟨e', x', y'⟩ := W.control hs hc bound d' b'
  have work_le : W.energy d' b' - W.energy d b ≤
      (W.radius s d' b' + W.radius s d b) *
        (‖W.R (W.amp d d' b')‖ + ‖W.S (W.far d b b')‖) := by
    rw [W.work, mul_add]
    apply add_le_add
    · exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add x' x)) (norm_nonneg _))
    · exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add y' y)) (norm_nonneg _))
  by_cases hp : 0 < W.radius s d' b' + W.radius s d b
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [e, e'] at work_le
    linarith only [work_le]
  · have hr : W.radius s d' b' = 0 :=
      by linarith only [x, x', norm_nonneg (W.R d), norm_nonneg (W.R d'), not_lt.mp hp]
    rw [hr, mul_zero]
    exact add_nonneg (mul_nonneg (by linarith) ((norm_nonneg _).trans x))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Global order p for both weighted fields at a finite time T. Here d
and b are errors in D and B. The initial error is bounded in the energy
radius and the two weighted increments are bounded at every step. -/
theorem estimate (d : ℕ → X) (b : ℕ → Y) (N p : ℕ)
    {τ C₀ C T : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hT : N * τ ≤ T)
    (initial : W.radius s (d 0) (b 0) ≤ C₀ * τ^p)
    (localError : ∀ m < N, ‖W.R (W.amp (d m) (d (m+1)) (b (m+1)))‖ +
      ‖W.S (W.far (d m) (b m) (b (m+1)))‖ ≤ C * τ^(p+1)) :
    max ‖W.R (d N)‖ ‖W.S (b N)‖ ≤ (C₀ + T * C / (1-s/2)) * τ^p := by
  have hm : 0 < 1-s/2 := by linarith
  have le (n : ℕ) (hn : n ≤ N) :
      (1-s/2) * W.radius s (d n) (b n) ≤ (1-s/2) * (C₀ * τ^p) + n * (C * τ^(p+1)) := by
    induction n with
    | zero => simpa using mul_le_mul_of_nonneg_left initial hm.le
    | succ n ih =>
      refine (W.step hs hc bound (d n) (d (n+1)) (b n) (b (n+1))).trans ?_
      refine (add_le_add (ih (Nat.le_of_succ_le hn)) (localError n hn)).trans_eq ?_
      push_cast
      ring
  have r := (W.control hs hc bound (d N) (b N)).2
  refine (max_le r.1 r.2).trans ((mul_le_mul_iff_right₀ hm).mp ?_)
  refine (le N le_rfl).trans ?_
  calc
    _ = (1-s/2) * (C₀ * τ^p) + (N * τ) * (C * τ^p) := by rw [pow_succ]; ring
    _ ≤ (1-s/2) * (C₀ * τ^p) + T * (C * τ^p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hT (by positivity))
    _ = _ := by field_simp

end Scheme


private def mode (q : ℝ) : Scheme ℝ ℝ where
  R := LinearMap.id
  S := LinearMap.id
  C := q • LinearMap.id
  Q := q • LinearMap.id
  rSymm _ _ := rfl
  sSymm _ _ := rfl
  adjoint x y := by simp; ring

private theorem mismatch {q : ℝ} (hq : 0 ≤ q) :
    |2 * Real.sin (q/2) - q| ≤ q^3 / 24 := by
  have h := Real.abs_sub_sin_le (q/2)
  rw [abs_of_nonneg (show 0 ≤ q/2 by positivity)] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

private theorem local_mode (q : ℝ) (hq : 0 ≤ q) (d b : ℕ → ℝ) (n : ℕ)
    (hf : b (n+1) = b n - q * d n)
    (ha : d (n+1) = d n + q * b (n+1)) :
    let x k := d k - Real.cos (k*q)
    let y k := b k + Real.sin (k*q-q/2)
    |x (n+1) - x n - q * y (n+1)| + |y (n+1) - y n + q * x n| ≤ q^3 / 12 := by
  intro x y
  have t : (↑(n+1 : ℕ) : ℝ) * q - q/2 = n*q + q/2 := by push_cast; ring
  have e : x (n+1) - x n - q * y (n+1) =
      (2*Real.sin (q/2)-q) * Real.sin (n*q + q/2) := by
    dsimp [x, y]
    rw [ha, t]
    have h := Real.cos_sub_cos (n*q) ((↑(n+1 : ℕ) : ℝ)*q)
    rw [show (n*q + (↑(n+1 : ℕ) : ℝ)*q)/2 = n*q + q/2 by linarith,
      show (n*q - (↑(n+1 : ℕ) : ℝ)*q)/2 = -(q/2) by linarith, Real.sin_neg] at h
    linarith only [h]
  have m : y (n+1) - y n + q * x n =
      (2*Real.sin (q/2)-q) * Real.cos (n*q) := by
    dsimp [x, y]
    rw [hf, t]
    have h := Real.sin_sub_sin (n*q+q/2) (n*q-q/2)
    rw [show (n*q+q/2-(n*q-q/2))/2 = q/2 by ring,
      show (n*q+q/2+(n*q-q/2))/2 = n*q by ring] at h
    linarith only [h]
  rw [e, m, abs_mul, abs_mul]
  have bound (a : ℝ) (hl : a ≤ 1) :
      |2*Real.sin (q/2)-q| * a ≤ q^3 / 24 :=
    (mul_le_of_le_one_right (abs_nonneg _) hl).trans (mismatch hq)
  linarith only [bound _ (Real.abs_sin_le_one (n*q+q/2)), bound _ (Real.abs_cos_le_one (n*q))]

/-- Concrete second-order convergence in coordinate time for a single
normalised singular mode of the weighted curl pair with frequency ω.
The exact pair is cos(ωt), −sin(ωt), with the magnetic value sampled
half a step earlier. The local consistency estimate is proved here.
This compares against the spatially discrete mode, without estimating
spatial truncation or assuming global separability of the metric. -/
theorem mode_error {ω τ T : ℝ} (hω : 0 ≤ ω) (hτ : 0 ≤ τ) (hc : ω * τ ≤ 1)
    (d b : ℕ → ℝ) (hd : d 0 = 1) (hb : b 0 = Real.sin (ω*τ/2))
    (hf : ∀ n, b (n+1) = b n - ω * τ * d n)
    (ha : ∀ n, d (n+1) = d n + ω * τ * b (n+1))
    (N : ℕ) (hT : N * τ ≤ T) :
    max |d N - Real.cos (N*(ω*τ))| |b N + Real.sin (N*(ω*τ)-ω*τ/2)| ≤
      T * ω^3 / 6 * τ^2 := by
  let q := ω * τ
  let x (k : ℕ) := d k - Real.cos (k*q)
  let y (k : ℕ) := b k + Real.sin (k*q-q/2)
  have hq : 0 ≤ q := mul_nonneg hω hτ
  have h : ∀ z, ‖(mode q).scaled z‖ ≤ 1 * ‖z‖ := by
    intro z
    change ‖q * z‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have i : (mode q).radius 1 (x 0) (y 0) ≤ 0 * τ^2 := by
    have ex : x 0 = 0 := by simp [x, hd]
    have ey : y 0 = 0 := by simp [y, hb, q]
    simp [ex, ey, Scheme.radius, Scheme.energy, Yee.energy, Scheme.scaled, mode]
  have j (m : ℕ) (_hm : m < N) :
      ‖(mode q).R ((mode q).amp (x m) (x (m+1)) (y (m+1)))‖ +
      ‖(mode q).S ((mode q).far (x m) (y m) (y (m+1)))‖ ≤ ω^3 / 12 * τ^(2+1) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (local_mode q hq d b m (hf m) (ha m)).trans_eq (by unfold q; ring)
  have r := (mode q).estimate zero_le_one one_lt_two h x y N 2 hτ (by positivity) hT i j
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at r
  exact r.trans_eq (by ring)


namespace Scheme
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (W : Scheme X Y)

/-- For any singular pair of the weighted curl, the modal projections of
the full staggered grid evolve by the scalar scheme. Thus the explicit
second-order error bound holds in this mode even in the presence of
other modes. The two initial projections specify the phase convention. -/
theorem projection_error {ω τ T : ℝ} (hω : 0 ≤ ω) (hτ : 0 ≤ τ) (hc : ω * τ ≤ 1)
    (u : X) (v : Y) (hu : W.scaled u = (ω*τ) • v)
    (hv : W.R (W.Q (W.S v)) = (ω*τ) • u)
    (d : ℕ → X) (b : ℕ → Y)
    (hd : ⟪W.R (d 0), u⟫_ℝ = 1) (hb : ⟪W.S (b 0), v⟫_ℝ = Real.sin (ω*τ/2))
    (hf : ∀ n, b (n+1) = b n - W.C (W.R (W.R (d n))))
    (ha : ∀ n, d (n+1) = d n + W.Q (W.S (W.S (b (n+1)))))
    (N : ℕ) (hT : N * τ ≤ T) :
    max |⟪W.R (d N), u⟫_ℝ - Real.cos (N*(ω*τ))|
        |⟪W.S (b N), v⟫_ℝ + Real.sin (N*(ω*τ)-ω*τ/2)| ≤ T * ω^3 / 6 * τ^2 := by
  apply mode_error hω hτ hc (fun n => ⟪W.R (d n), u⟫_ℝ)
    (fun n => ⟪W.S (b n), v⟫_ℝ) hd hb _ _ N hT
  · intro n
    rw [hf, map_sub, inner_sub_left]
    rw [show W.S (W.C (W.R (W.R (d n)))) = W.scaled (W.R (d n)) by rfl,
      W.adj, hv, real_inner_smul_right]
  · intro n
    rw [ha, map_add, inner_add_left, add_right_inj, real_inner_comm u _]
    rw [← W.adj, hu, real_inner_smul_left, real_inner_comm v]

end Scheme

open Filter Topology

/-- Convergence under mesh refinement, allowing a different spatial grid
and different field spaces at each resolution. A common CFL margin,
bounded final times, vanishing step sizes, initial order p > 0 and
increment order p+1 suffice. The number of steps need not be bounded. -/
theorem converge {X Y : ℕ → Type*}
    [∀ k, NormedAddCommGroup (X k)] [∀ k, InnerProductSpace ℝ (X k)]
    [∀ k, NormedAddCommGroup (Y k)] [∀ k, InnerProductSpace ℝ (Y k)]
    (W : ∀ k, Scheme (X k) (Y k)) (d : ∀ k, ℕ → X k) (b : ∀ k, ℕ → Y k)
    (τ : ℕ → ℝ) (N : ℕ → ℕ) {s C₀ C T : ℝ} {p : ℕ}
    (hs : 0 ≤ s) (hc : s < 2) (bound : ∀ k x, ‖(W k).scaled x‖ ≤ s * ‖x‖)
    (hp : p ≠ 0) (hτ : ∀ k, 0 ≤ τ k) (lim : Tendsto τ atTop (𝓝 0))
    (hC : 0 ≤ C) (hT : ∀ k, N k * τ k ≤ T)
    (initial : ∀ k, (W k).radius s (d k 0) (b k 0) ≤ C₀ * τ k ^ p)
    (localError : ∀ k m, m < N k →
      ‖(W k).R ((W k).amp (d k m) (d k (m+1)) (b k (m+1)))‖ +
      ‖(W k).S ((W k).far (d k m) (b k m) (b k (m+1)))‖ ≤ C * τ k ^ (p+1)) :
    Tendsto (fun k => max ‖(W k).R (d k (N k))‖ ‖(W k).S (b k (N k))‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => le_max_of_le_left (norm_nonneg _))
    (fun k => (W k).estimate hs hc (bound k) (d k) (b k) (N k) p (hτ k) hC (hT k)
      (initial k) (localError k)) ?_
  simpa only [zero_pow hp, mul_zero] using (lim.pow p).const_mul (C₀ + T * C / (1-s/2))

/-- Samples of a static diagonal metric, one scalar field component per
grid degree of freedom. Electric and magnetic samples need not coincide. -/
structure Samples (ι : Type*) where
  lapse : ι → ℝ
  length : ι → Fin 3 → ℝ
  axis : ι → Fin 3
  positive : ∀ k, 0 < lapse k
  regular : ∀ k i, 0 < length k i

namespace Samples
variable {ι κ : Type*}
local notation "Grid" => EuclideanSpace ℝ

/-- Sampled constitutive coefficient cᵢ. -/
def coeff (A : Samples ι) (k : ι) := weight (A.lapse k) (A.length k) (A.axis k)

/-- Positive square root of the sampled metric multiplier. -/
def root (A : Samples ι) : Grid ι →ₗ[ℝ] Grid ι where
  toFun z := WithLp.toLp 2 (fun k => Real.sqrt (A.coeff k) * z k)
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c u := by ext k; simp; ring

private theorem positive_coeff (A : Samples ι) (k : ι) : 0 < A.coeff k :=
  weight_pos (A.positive k) (A.regular k) _

/-- Applying the square root twice recovers the true, unscaled constitutive
law at each sample. -/
theorem square (A : Samples ι) (z : Grid ι) (k : ι) :
    A.root (A.root z) k = A.coeff k * z k := by
  change Real.sqrt (A.coeff k) * (Real.sqrt (A.coeff k) * z k) = _
  rw [← mul_assoc, Real.mul_self_sqrt (A.positive_coeff k).le]

/-- The algebraic weighted updates sample the electric and magnetic
covectors of the same spacetime field under the orthogonal metric law. -/
theorem field_values (A : Samples ι) (p : ι → SpaceTime 3) (w : SpaceTime 3 → ℝ)
    (gi F : SpaceTime 3 → Tensor) (hs : ∀ x i j, F x i j = -F x j i)
    (hg : ∀ k, gi (p k) = inverse (A.lapse k) (A.length k))
    (hw : ∀ k, w (p k) = A.lapse k * (A.length k 0 * A.length k 1 * A.length k 2))
    (k : ι) :
    let G := flux w gi F
    let D : Grid ι := WithLp.toLp 2 fun l => displacement G (A.axis l) (p l)
    let B : Grid ι := WithLp.toLp 2 fun l => axial F (A.axis l) (p l)
    A.root (A.root D) k = electric F (A.axis k) (p k) ∧
    A.root (A.root B) k = axial G (A.axis k) (p k) := by
  intro G D B
  have h := constitutive (A.positive k) (A.regular k) (hs (p k)) (hg k) (hw k) (A.axis k)
  rw [square, square]
  exact ⟨h.1.symm, h.2.symm⟩

variable [Fintype ι] [Fintype κ]

/-- The sampled weight is self-adjoint in the Euclidean grid norm. -/
theorem symmetric (A : Samples ι) (u v : Grid ι) :
    ⟪A.root u, v⟫_ℝ = ⟪u, A.root v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Real.sqrt (A.coeff i) * u i, v i⟫_ℝ = ⟪u i, Real.sqrt (A.coeff i) * v i⟫_ℝ
  rw [Real.inner_apply, Real.inner_apply]
  ring

private theorem root_bound (A : Samples ι) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, A.coeff k ≤ r^2) (u : Grid ι) : ‖A.root u‖ ≤ r * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (Real.sqrt (A.coeff i) * u i)^2 ≤ _
  rw [mul_pow, Real.sq_sqrt (A.positive_coeff i).le]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

variable (A : Samples ι) (B : Samples κ)
    (C : Grid ι →ₗ[ℝ] Grid κ) (Q : Grid κ →ₗ[ℝ] Grid ι)
    (adj : ∀ x y, ⟪C x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)

/-- Construct a weighted scheme from two grids of metric samples and
an adjoint pair of integrated curls. -/
def scheme : Scheme (Grid ι) (Grid κ) where
  R := A.root
  S := B.root
  C := C
  Q := Q
  rSymm := A.symmetric
  sSymm := B.symmetric
  adjoint := adj

/-- Sufficient Courant bound from the two metric maxima and the bare
integrated curl norm. Require b·k·a < 2 for the convergence theorem. -/
theorem courant {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hA : ∀ i, A.coeff i ≤ a^2) (hB : ∀ i, B.coeff i ≤ b^2)
    (hC : ∀ z, ‖C z‖ ≤ k * ‖z‖) (u : Grid ι) :
    ‖(scheme A B C Q adj).scaled u‖ ≤ b * k * a * ‖u‖ := by
  refine (B.root_bound hb hB (C (A.root u))).trans ?_
  rw [mul_assoc (b*k), mul_assoc b k]
  exact mul_le_mul_of_nonneg_left
    ((hC _).trans (mul_le_mul_of_nonneg_left (A.root_bound ha hA _) hk)) hb

end Samples

end PhyslibElectromagnetism.Curved.Numerics
