/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MetricDensity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic kernel of the Palatini connection variation

Take A = Γ − Γ(g) in Physlib's index order, Aᵏᵢⱼ with derivative index i.
The term bilinear in A and a perturbation L is obtained from the two
quadratic products in the Ricci tensor. We solve for its full kernel
in four dimensions. For unrestricted variations there is one free
covector, acting by Aᵏᵢⱼ = δᵏⱼ Vᵢ. For torsion-free connections it
suffices to use torsion-free variations to get A = 0.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity.Palatini
open Finset GeneralRelativity

/-- One upper and two lower indices of a connection difference at one event. -/
abbrev Slots := Idx → Tensor

/-- Symmetry of the last two indices in the coordinate basis. -/
def TorsionFree (A : Slots) : Prop := ∀ a b c, A a b c = A a c b

/-- Projective shift of a connection in the derivative-first convention. -/
def shift (V : Form) : Slots := fun a b c => if a = c then V b else 0

/-- Bilinear part of the inverse metric contraction of Ricci, obtained
by inserting A + sL in its quadratic terms and retaining the linear term. -/
def cross (B : Tensor) (A L : Slots) : ℝ :=
  ∑ i, ∑ j, B i j * ∑ k, ∑ a, (L k k a * A a j i + A k k a * L a j i -
    (L k j a * A a k i + A k j a * L a k i))

/-- A projective shift pairs to zero with every perturbation, including
those with torsion. This cancellation needs no signature condition. -/
theorem cross_shift (B : Tensor) (V : Form) (L : Slots) : cross B (shift V) L = 0 := by
  unfold cross
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
  simp only [shift, ite_mul, mul_ite, zero_mul, mul_zero, sum_sub_distrib,
    sum_add_distrib, sum_ite_eq', sum_ite_eq, mem_univ, ite_true]
  ring

/-- Additivity in the perturbation. -/
theorem cross_add (B : Tensor) (A L M : Slots) :
    cross B A (L + M) = cross B A L + cross B A M := by
  simp only [cross, Pi.add_apply, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring

/-- Scalar multiplication in the perturbation. -/
theorem cross_smul (B : Tensor) (A L : Slots) (s : ℝ) :
    cross B A (s • L) = s * cross B A L := by
  simp only [cross, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private def down (g : Tensor) (A : Slots) (i j k : Idx) :=
  ∑ a, g i a * A a j k

private def S (B : Tensor) (X : Slots) (i : Idx) :=
  ∑ j, ∑ k, B j k * X i k j

private def T (B : Tensor) (X : Slots) (i : Idx) :=
  ∑ j, ∑ k, B j k * X k j i

private def law (g B : Tensor) (X : Slots) (a p q : Idx) :=
  g a p * S B X q + g p q * T B X a - (X q a p + X p q a)

variable {C : CoordinateMetric 3} {x : SpaceTime 3} (h : Regular C x)
local notation "g" => C.gComp x
local notation "B" => C.ginvComp x

include h in
private theorem trace₁ (u : Form) (i : Idx) :
    (∑ j, ∑ k, B j k * (g k i * u j)) = u i := by
  simp only [← mul_assoc, ← sum_mul, C.sum_ginv_mul_g h.mem, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

include h in
private theorem trace₂ (u : Form) (i : Idx) :
    (∑ j, ∑ k, B j k * (g j i * u k)) = u i := by
  rw [sum_comm, ← trace₁ h u i]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [C.ginvComp_symm h.mem j k]

include h in
private theorem trace₃ (r : ℝ) :
    (∑ j, ∑ k, B j k * (g j k * r)) = 4*r := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, ← C.sum_ginvComp_mul_gComp h.mem]
  simp only [sum_mul, mul_assoc]

private theorem cyclic {X : Slots} (he : ∀ a p q, law g B X a p q = 0) (i j k : Idx) :
    2 * X i j k = g k j * (S B X i - T B X i) + g k i * (T B X j + S B X j) +
      g j i * (T B X k - S B X k) := by
  have a := he j k i
  have b := he k i j
  have c := he i j k
  unfold law at a b c
  rw [C.gComp_symm x j k] at a
  rw [C.gComp_symm x i j] at b
  rw [C.gComp_symm x i j, C.gComp_symm x j k] at c
  linear_combination -a - b + c

include h in
private theorem traces {X : Slots} (he : ∀ a p q, law g B X a p q = 0) (i : Idx) :
    S B X i = T B X i := by
  have e : 2 * S B X i =
      4 * (S B X i - T B X i) + (T B X i + S B X i) + (T B X i - S B X i) := by
    calc
      _ = ∑ j, ∑ k, B j k * (2 * X i k j) := by
        unfold S
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = (∑ j, ∑ k, B j k * (g j k * (S B X i - T B X i))) +
          (∑ j, ∑ k, B j k * (g j i * (T B X k + S B X k))) +
          (∑ j, ∑ k, B j k * (g k i * (T B X j - S B X j))) := by
        simp only [cyclic he, mul_add, sum_add_distrib]
      _ = _ := by
        rw [trace₃ h, trace₂ h (fun k => T B X k + S B X k),
          trace₁ h (fun j => T B X j - S B X j)]
  linarith only [e]

include h in
private theorem solve {A : Slots} (he : ∀ a p q, law g B (down g A) a p q = 0) :
    A = shift (S B (down g A)) := by
  let X := down g A
  have e (i j k : Idx) : X i j k = g i k * S B X j := by
    have t' := cyclic he i j k
    have d := traces h he
    change 2 * X i j k = _ at t'
    simp only [d, sub_self, mul_zero, zero_add, add_zero] at t'
    unfold X
    rw [C.gComp_symm x i k, d]
    linarith only [t']
  funext a j k
  have hr : (∑ i, B a i * X i j k) = A a j k :=
    C.contract_ginvComp_gComp h.mem a (fun l => A l j k)
  rw [← hr]
  simp only [e, ← mul_assoc, ← sum_mul, C.sum_ginv_mul_g h.mem]
  unfold shift
  split <;> simp [X]

include h in
private theorem symmetric_law {X : Slots} (hs : TorsionFree X)
    (he : ∀ a p q, law g B X a p q + law g B X a q p = 0) :
    ∀ a p q, law g B X a p q = 0 := by
  have hz (i : Idx) : S B X i = 0 := by
    have aux (j k : Idx) :
        B j k * (g j i * S B X k) + B j k * (g j k * S B X i) +
          2 * (B j k * (g k i * T B X j)) =
          2 * (B j k * X k j i + B j k * X i k j) := by
      have e := he j i k
      unfold law at e
      rw [C.gComp_symm x i k, hs i j k, hs k i j] at e
      linear_combination B j k * e
    have sum := sum_congr (s₁ := univ) rfl (fun j _ => sum_congr (s₁ := univ) rfl
      (fun k _ => aux j k))
    simp only [sum_add_distrib, ← mul_sum] at sum
    rw [trace₂ h (S B X), trace₃ h, trace₁ h (T B X)] at sum
    change _ = 2 * (T B X i + S B X i) at sum
    linarith only [sum]
  intro a p q
  have e := he a p q
  unfold law at *
  simp only [hz, mul_zero, zero_add] at e ⊢
  rw [C.gComp_symm x q p, hs q p a, hs p a q] at e
  linarith only [e]

private def probe (metric : Tensor) (a p q : Idx) : Slots :=
  fun k j i => if k = a then metric j p * metric i q else 0

include h in
private theorem contracted (A : Slots) (a : Idx) :
    T B (down g A) a = ∑ k, A k k a := by
  unfold T down
  exact sum_congr rfl fun j _ => C.contract_ginvComp_gComp h.mem j (fun k => A k j a)

include h in
private theorem probe_cross (A : Slots) (a p q : Idx) :
    cross B A (probe g a p q) = law g B (down g A) a p q := by
  let X := down g A
  have e (i j : Idx) :
      (∑ k, ∑ b, (probe g a p q k k b * A b j i + A k k b * probe g a p q b j i -
        (probe g a p q k j b * A b k i + A k j b * probe g a p q b k i))) =
      g a p * X q j i + g j p * (g i q * T B X a) -
        (g j p * X q a i + g i q * X p j a) := by
    simp only [probe, X, contracted h, down, ite_mul, mul_ite, zero_mul, mul_zero,
      sum_sub_distrib, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true, mul_sum]
    rw [show (∑ k, A k k a * (g j p * g i q)) = ∑ k, g j p * (g i q * A k k a)
      by exact sum_congr rfl fun _ _ => by ring]
    rw [show (∑ k, A k j a * (g k p * g i q)) = ∑ k, g i q * (g p k * A k j a)
      by exact sum_congr rfl fun k _ => by rw [C.gComp_symm x k p]; ring]
    simp only [C.gComp_symm x _ q, mul_assoc]
  unfold cross
  simp only [e]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [trace₁ h (fun i => g i q * T B X a), trace₁ h (X q a),
    trace₂ h (fun j => X p j a)]
  unfold law S
  simp only [mul_sum, X]
  congr 2
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include h in
/-- In four dimensions the full kernel consists exactly of the
projective shifts. The converse holds for arbitrary, possibly
torsionful, variations. -/
theorem cross_zero_iff (A : Slots) :
    (∀ L, cross B A L = 0) ↔ ∃ V, A = shift V := by
  constructor
  · intro hz
    exact ⟨_, solve h (fun a p q => by rw [← probe_cross h]; exact hz _)⟩
  · rintro ⟨V, rfl⟩ L
    exact cross_shift _ _ _

include h in
/-- If the connection is torsion free, even testing only the symmetric
directions determines it uniquely. -/
theorem symmetric_kernel {A : Slots} (ha : TorsionFree A)
    (hz : ∀ L, TorsionFree L → cross B A L = 0) : A = 0 := by
  have hd : TorsionFree (down g A) := by
    intro a b c
    unfold down
    simp only [ha _ b c]
  have he (a p q : Idx) :
      law g B (down g A) a p q + law g B (down g A) a q p = 0 := by
    rw [← probe_cross h, ← probe_cross h, ← cross_add]
    apply hz
    intro i j k
    simp only [probe, Pi.add_apply]
    split <;> ring
  let V := S B (down g A)
  have eq : A = shift V := solve h (symmetric_law h hd he)
  have hv (i : Idx) : V i = 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    have e := ha j i j
    rw [eq] at e
    simpa [shift, hj] using e
  rw [eq]
  funext a b c
  simp [shift, hv]

end PhyslibElectromagnetism.Curved.Gravity.Palatini
