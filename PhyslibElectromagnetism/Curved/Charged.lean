/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination

/-!
# A charged test particle from the minimally coupled Lagrangian

Use geometric units G = c = 1, signature (−,+,+,+), charge q per unit mass
and an affine parameter (proper time for a unit timelike tangent). We use
Physlib's chart basis and the covector Euler–Lagrange convention of
ClassicalMechanics.EulerLagrange, with local differentiability hypotheses.
The chart need only contain the trajectory. The metric is a symmetric
array, since neither an inverse nor a choice of signature enters the
lower-index calculation. Constant Minkowski components and A = 0 give
straight-line solutions with any constant velocity.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Charged

open scoped SpaceTime
open Set

/-- Metric contraction, with both arguments contravariant. -/
def pair (g : Tensor) (u v : Form) := ∑ i, ∑ j, u i * g i j * v j

/-- Covector on a vector, with the vector written first. -/
def contract (u p : Form) := ∑ i, u i * p i

/-- The mechanical momentum covector per unit mass. -/
def lower (g : Tensor) (v : Form) (i : Idx) := ∑ j, g i j * v j

/-- Local kinetic and electromagnetic terms, in units of rest energy. -/
def lagrangian (q : ℝ) (g : SpaceTime 3 → Tensor) (A : SpaceTime 3 → Form)
    (x : SpaceTime 3) (v : Form) := (1/2 : ℝ) * pair (g x) v v + q * contract v (A x)

/-- Assemble the chart derivative of a curve from its four components. -/
def tangent (u : Form) : SpaceTime 3 := ∑ i, u i • Lorentz.Vector.basis i

private theorem pair_symm {g : Tensor} (hs : ∀ i j, g i j = g j i) (v u : Form) :
    pair g u v = pair g v u := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

private theorem pair_eq (g : Tensor) (u v : Form) :
    pair g u v = contract u (lower g v) := by
  simp only [pair, contract, lower, Finset.mul_sum, mul_assoc]

private theorem dpair {g : ℝ → Tensor} {u v : ℝ → Form} {t : ℝ}
    {G : Tensor} {U V : Form} (hg : ∀ i j, HasDerivAt (fun s => g s i j) (G i j) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (U i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (V i) t) :
    HasDerivAt (fun s => pair (g s) (u s) (v s))
      (pair (g t) U (v t) + pair G (u t) (v t) + pair (g t) (u t) V) t := by
  simp only [pair, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  apply (((hu i).mul (hg i j)).mul (hv j)).congr_deriv
  simp [add_mul]

private theorem dcontract {u v : ℝ → Form} {t : ℝ} {U V : Form}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (U i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (V i) t) :
    HasDerivAt (fun s => contract (u s) (v s))
      (contract U (v t) + contract (u t) V) t := by
  simp only [contract, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hu i).mul (hv i)

variable {g : SpaceTime 3 → Tensor} {A : SpaceTime 3 → Form} {q : ℝ}
  {x : SpaceTime 3} {y : ℝ → SpaceTime 3} {u : ℝ → Form} {t : ℝ}

/-- Canonical momentum ∂L/∂vⁱ evaluated as an actual velocity derivative. -/
theorem momentum (q : ℝ) (A : SpaceTime 3 → Form) (v : Form) (i : Idx)
    (hs : ∀ j k, g x j k = g x k j) :
    deriv (fun h : ℝ => lagrangian q g A x (v + h • (Pi.single i 1 : Form))) 0 =
      lower (g x) v i + q * A x i := by
  let e : Form := Pi.single i 1
  let w := fun h : ℝ => v + h • e
  have hw (j : Idx) : HasDerivAt (fun h => w h j) (e j) 0 := by
    simpa [w] using (((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (v j))
  have hp := dpair (g := fun _ => g x) (u := w) (v := w) (G := 0)
    (fun j k => hasDerivAt_const 0 (g x j k)) hw hw
  have hc := dcontract (u := w) (v := fun _ => A x) (V := 0) hw
    (fun j => hasDerivAt_const 0 (A x j))
  refine (((hp.const_mul (1/2 : ℝ)).add (hc.const_mul q)).congr_deriv ?_).deriv
  rw [show w 0 = v by simp [w], pair_symm hs e v, pair_eq (g x) e v]
  simp [contract, e, pair, Pi.single_apply]
  ring

/-- Derivatives of the covariant metric in one chart direction. -/
def dg (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j k : Idx) :=
  ∂_ i (fun y => g y j k) x

/-- Derivatives of the potential in one chart direction. -/
def dA (A : SpaceTime 3 → Form) (x : SpaceTime 3) (i j : Idx) :=
  ∂_ i (fun y => A y j) x

private theorem along_line (i : Idx) {f : SpaceTime 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun h : ℝ => f (x + h • Lorentz.Vector.basis i)) (∂_ i f x) 0 := by
  have hh : HasDerivAt (fun h : ℝ => x + h • Lorentz.Vector.basis i)
      (Lorentz.Vector.basis i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (Lorentz.Vector.basis i)).const_add x)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)

/-- The position derivative holds the coordinate velocity fixed. -/
theorem position (q : ℝ) (v : Form) (i : Idx)
    (hg : ∀ j k, DifferentiableAt ℝ (fun z => g z j k) x)
    (ha : ∀ j, DifferentiableAt ℝ (fun z => A z j) x) :
    deriv (fun h : ℝ => lagrangian q g A (x + h • Lorentz.Vector.basis i) v) 0 =
      (1/2 : ℝ) * pair (dg g x i) v v + q * contract v (dA A x i) := by
  let z := fun h : ℝ => x + h • Lorentz.Vector.basis i
  have hv (j : Idx) := hasDerivAt_const (0 : ℝ) (v j)
  have hp := dpair (g := fun s => g (z s)) (u := fun _ => v) (v := fun _ => v)
    (U := 0) (V := 0) (G := dg g x i) (fun j k => along_line i (hg j k)) hv hv
  have hc := dcontract (u := fun _ => v) (v := fun s => A (z s)) (U := 0) (V := dA A x i)
    hv (fun j => along_line i (ha j))
  refine (((hp.const_mul (1/2 : ℝ)).add (hc.const_mul q)).congr_deriv ?_).deriv
  simp [pair, contract]

/-- Euler–Lagrange equations as d(∂L/∂vⁱ)/dτ = ∂L/∂xⁱ.
Both partials are derivatives of the same minimally coupled Lagrangian. -/
def EulerLagrange (q : ℝ) (g : SpaceTime 3 → Tensor) (A : SpaceTime 3 → Form)
    (y : ℝ → SpaceTime 3) (u : ℝ → Form) (t : ℝ) : Prop :=
  ∀ i : Idx, HasDerivAt (fun s =>
    deriv (fun h : ℝ => lagrangian q g A (y s) (u s + h • (Pi.single i 1 : Form))) 0)
    (deriv (fun h : ℝ => lagrangian q g A (y t + h • Lorentz.Vector.basis i) (u t)) 0) t

private theorem along {f : SpaceTime 3 → ℝ} {v : Form}
    (hy : HasDerivAt y (tangent v) t) (hf : DifferentiableAt ℝ f (y t)) :
    HasDerivAt (fun s => f (y s)) (∑ i, v i * ∂_ i f (y t)) t := by
  apply (hf.hasFDerivAt.comp_hasDerivAt t hy).congr_deriv
  simp [SpaceTime.deriv_eq, tangent, map_sum]

/-- Lorentz force in covector form. Subtracting the half-metric derivative
from the rate of mechanical momentum gives the covariant acceleration.
All along-curve derivatives follow from the chart chain rule. -/
theorem mechanical (hs : ∀ s i j, g (y s) i j = g (y s) j i)
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (y t))
    (ha : ∀ i, DifferentiableAt ℝ (fun z => A z i) (y t))
    (hy : HasDerivAt y (tangent (u t)) t)
    (he : EulerLagrange q g A y u t) (i : Idx) :
    HasDerivAt (fun s => lower (g (y s)) (u s) i)
      ((1/2 : ℝ) * pair (dg g (y t) i) (u t) (u t) +
        q * contract (u t) (field A (y t) i)) t := by
  have h := he i
  simp_rw [fun s => momentum q A (u s) i (hs s), position q (u t) i hg ha] at h
  have hA := (along hy (ha i)).const_mul q
  have H := h.sub hA
  simp only [Pi.sub_def, add_sub_cancel_right] at H
  apply H.congr_deriv
  simp only [contract, field, curl, dA, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Christoffel symbols of the first kind Γᵢⱼₖ, with the first index
lowered. They require only first partial derivatives of g. -/
def gamma (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j k : Idx) :=
  (dg g x j i k + dg g x k i j - dg g x i j k) / 2

private def changeMetric (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (v : Form)
    (i j : Idx) := ∑ k, v k * dg g x k i j

private theorem gamma_pair (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (v : Form)
    (i : Idx) :
    pair (gamma g x i) v v = lower (changeMetric g x v) v i -
      (1/2 : ℝ) * pair (dg g x i) v v := by
  have h₁ : lower (changeMetric g x v) v i =
      ∑ j, ∑ k, v j * dg g x j i k * v k := by
    simp only [lower, changeMetric, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h₂ : lower (changeMetric g x v) v i =
      ∑ j, ∑ k, v j * dg g x k i j * v k := by
    simp only [lower, changeMetric, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  calc
    _ = (1/2 : ℝ) * ((∑ j, ∑ k, v j * dg g x j i k * v k) +
        (∑ j, ∑ k, v j * dg g x k i j * v k) - pair (dg g x i) v v) := by
      simp only [pair, gamma, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [← h₁, ← h₂]; ring

/-- The lower-index Lorentz equation gᵢⱼaʲ + Γᵢⱼₖuʲuᵏ = qFᵢⱼuʲ follows
from Euler–Lagrange and a differentiable chart velocity. The acceleration
a is the ordinary derivative of the velocity components. -/
theorem lorentz {a : Form} (hs : ∀ s i j, g (y s) i j = g (y s) j i)
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (y t))
    (ha : ∀ i, DifferentiableAt ℝ (fun z => A z i) (y t))
    (hy : HasDerivAt y (tangent (u t)) t)
    (hu : ∀ j, HasDerivAt (fun s => u s j) (a j) t)
    (he : EulerLagrange q g A y u t) (i : Idx) :
    lower (g (y t)) a i + pair (gamma g (y t) i) (u t) (u t) =
      q * contract (u t) (field A (y t) i) := by
  have hm : HasDerivAt (fun s => lower (g (y s)) (u s) i)
      (lower (changeMetric g (y t) (u t)) (u t) i + lower (g (y t)) a i) t := by
    simp only [lower, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (along hy (hg i j)).mul (hu j)
  rw [gamma_pair]
  linear_combination hm.unique (mechanical hs hg ha hy he i)

/-- An electromagnetic field does no work along the four-velocity
itself. This is orthogonality in spacetime, not a claim about spatial work. -/
theorem orthogonal (A : SpaceTime 3 → Form) (x : SpaceTime 3) (v : Form) :
    contract v (fun i => contract v (field A x i)) = 0 := by
  suffices contract v (fun i => contract v (field A x i)) =
      -contract v (fun i => contract v (field A x i)) by linarith
  simp only [contract, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [field_skew A x j i]
  ring

private theorem metric_rate (g : SpaceTime 3 → Tensor) (x : SpaceTime 3) (v : Form) :
    pair (changeMetric g x v) v v = contract v (fun i => pair (dg g x i) v v) := by
  simp only [pair, changeMetric, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => ∑ k, v i * (v j * dg g x i j k * v k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The derivative of g(u,u) vanishes. The metric and potential need
only be differentiable at the event, with a differentiable velocity there. -/
theorem norm_deriv {a : Form} (hs : ∀ s i j, g (y s) i j = g (y s) j i)
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (y t))
    (ha : ∀ i, DifferentiableAt ℝ (fun z => A z i) (y t))
    (hy : HasDerivAt y (tangent (u t)) t)
    (hu : ∀ j, HasDerivAt (fun s => u s j) (a j) t)
    (he : EulerLagrange q g A y u t) :
    HasDerivAt (fun s => pair (g (y s)) (u s) (u s)) 0 t := by
  let m := fun s => lower (g (y s)) (u s)
  let f := fun i => (1/2 : ℝ) * pair (dg g (y t) i) (u t) (u t) +
    q * contract (u t) (field A (y t) i)
  have hm := dcontract (u := u) (v := m) (U := a) (V := f) hu (mechanical hs hg ha hy he)
  have hn := dpair (g := fun s => g (y s)) (u := u) (v := u) (U := a) (V := a)
    (G := changeMetric g (y t) (u t)) (fun i j => along hy (hg i j)) hu hu
  have hf : contract (u t) f =
      (1/2 : ℝ) * contract (u t) (fun i => pair (dg g (y t) i) (u t) (u t)) := by
    conv_rhs => rw [← add_zero (_ * _), ← mul_zero q, ← orthogonal A (y t) (u t)]
    have hadd (H G : Form) : contract (u t) (fun i => (1/2 : ℝ) * H i + q * G i) =
        (1/2 : ℝ) * contract (u t) H + q * contract (u t) G := by
      simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact hadd (fun i => pair (dg g (y t) i) (u t) (u t))
      (fun i => contract (u t) (field A (y t) i))
  rw [← metric_rate] at hf
  rw [hf] at hm
  have eq : (fun s => pair (g (y s)) (u s) (u s)) = fun s => contract (u s) (m s) :=
    funext fun s => pair_eq _ _ _
  have hh := hn
  rw [eq] at hh
  have heq := hh.unique hm
  apply hn.congr_deriv
  rw [pair_symm (hs t) a (u t), pair_eq (g (y t)) a (u t)] at heq ⊢
  dsimp [m] at heq
  linear_combination 2 * heq

/-- Timelike normalisation propagates along any classical solution on
an affine interval. The same argument preserves a null or spacelike value. -/
theorem norm_constant {a : ℝ → Form} {T : ℝ} (hT : t ≤ T)
    (hs : ∀ s i j, g (y s) i j = g (y s) j i)
    (h : ∀ s ∈ Icc t T, (∀ i j, DifferentiableAt ℝ (fun z => g z i j) (y s)) ∧
      (∀ i, DifferentiableAt ℝ (fun z => A z i) (y s)) ∧
      HasDerivAt y (tangent (u s)) s ∧ (∀ j, HasDerivAt (fun l => u l j) (a s j) s) ∧
      EulerLagrange q g A y u s) :
    pair (g (y T)) (u T) (u T) = pair (g (y t)) (u t) (u t) := by
  have dh : ∀ s ∈ Icc t T, HasDerivAt (fun l => pair (g (y l)) (u l) (u l)) 0 s := by
    intro s hl
    obtain ⟨hg, ha, hy, hu, he⟩ := h s hl
    exact norm_deriv hs hg ha hy hu he
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (f' := fun _ => 0) (fun s hl => (dh s hl).hasDerivWithinAt)
    (fun _ _ => by simp) T (right_mem_Icc.mpr hT)

/-- The canonical momentum covector includes the gauge potential. -/
def canonical (q : ℝ) (g : Tensor) (A v : Form) : Form := lower g v + q • A

/-- Hamiltonian per unit mass in the inverse metric gi. -/
def hamiltonian (q : ℝ) (gi : Tensor) (A p : Form) :=
  (1/2 : ℝ) * pair gi (p - q • A) (p - q • A)

/-- Legendre transform. The inverse metric recovers the tangent from the
kinetic covector and the Hamiltonian equals both p·u−L and half g(u,u).
Hence proper-time normalisation gives the shell 2H = −1. -/
theorem legendre (q : ℝ) (g : SpaceTime 3 → Tensor) (A : SpaceTime 3 → Form)
    (x : SpaceTime 3) (v : Form) (gi : Tensor)
    (hi : ∀ i j, (∑ k, gi i k * g x k j) = if i = j then 1 else 0) :
    let p := canonical q (g x) (A x) v
    lower gi (p - q • A x) = v ∧
      hamiltonian q gi (A x) p = (1/2 : ℝ) * pair (g x) v v ∧
      hamiltonian q gi (A x) p = contract v p - lagrangian q g A x v := by
  intro p
  have hp : p - q • A x = lower (g x) v := add_sub_cancel_right _ _
  have hv : lower gi (p - q • A x) = v := by
    rw [hp]
    ext i
    simp only [lower, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hi]
    simp
  have hk : hamiltonian q gi (A x) p = (1/2 : ℝ) * pair (g x) v v := by
    rw [hamiltonian, pair_eq, hv, hp, pair_eq]
    simp only [contract, mul_comm]
  refine ⟨hv, hk, ?_⟩
  have hc : contract v p = pair (g x) v v + q * contract v (A x) := by
    rw [pair_eq]
    simp [p, canonical, contract, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
      mul_left_comm]
  rw [hk, hc, lagrangian]
  ring

/-- Cyclic coordinate theorem. A stationary or axisymmetric chart with
the same potential symmetry conserves the corresponding canonical momentum
(−E or L). No assumption about the mechanical momentum is required. -/
theorem cyclic {T : ℝ} (i : Idx) (hT : t ≤ T)
    (hs : ∀ s j k, g (y s) j k = g (y s) k j)
    (h : ∀ s ∈ Icc t T, (∀ j k, DifferentiableAt ℝ (fun z => g z j k) (y s)) ∧
      (∀ j, DifferentiableAt ℝ (fun z => A z j) (y s)) ∧
      dg g (y s) i = 0 ∧ dA A (y s) i = 0 ∧ EulerLagrange q g A y u s) :
    canonical q (g (y T)) (A (y T)) (u T) i =
      canonical q (g (y t)) (A (y t)) (u t) i := by
  have dh : ∀ s ∈ Icc t T,
      HasDerivAt (fun l => canonical q (g (y l)) (A (y l)) (u l) i) 0 s := by
    intro s hl
    obtain ⟨hg, ha, hgi, hai, he⟩ := h s hl
    have hp := he i
    simp_rw [fun l => momentum q A (u l) i (hs l), position q (u s) i hg ha, hgi, hai] at hp
    apply hp.congr_deriv
    simp [pair, contract]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (f' := fun _ => 0) (fun s hl => (dh s hl).hasDerivWithinAt)
    (fun _ _ => by simp) T (right_mem_Icc.mpr hT)

end PhyslibElectromagnetism.Curved.Charged
