/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.MetricWork

/-!
# Local exchange of energy and momentum on a curved chart

For signature (−,+,+,+), Gaussian charge and G = c = 1, express the
Levi-Civita work term for symmetric stresses using the inverse metric.
Stationarity of the electromagnetic action then reduces combined
conservation to the sourced matter equations. Conservation itself is
an independent hypothesis, without an assumption of a Killing symmetry.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open GeneralRelativity SpaceTime Finset Filter Topology

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {F : SpaceTime 3 → Tensor}


/-- The upper-lower coordinate stress density for any covariant stress T.
Its divergence is taken on the first index. -/
def stressDensity (C : CoordinateMetric 3) (T : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) : ℝ :=
  weight C x * ∑ k, C.ginvComp x i k * T x k j

/-- A coordinate expression for the lower component of ∇ᵢTⁱⱼ, multiplied
by the volume density. -/
def transfer (C : CoordinateMetric 3) (T : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (j : Idx) : ℝ :=
  divergence (stressDensity C T) x j - weight C x * work C x (T x) j

/-- The inverse-metric derivative formula is the Levi-Civita connection
term for any symmetric stress. -/
theorem work_connection (h : Regular C x) (T : Tensor) (ht : ∀ i j, T i j = T j i) (j : Idx) :
    work C x T j = ∑ i, ∑ k, C.christoffel x k j i * ∑ a, C.ginvComp x i a * T a k := by
  let u (a b : Idx) := (∑ i, C.ginvComp x a i * C.christoffel x b j i) * T a b
  have d (a b : Idx) : ∂_ j (fun y => C.ginvComp y a b) x * T a b = -(u a b + u b a) := by
    rw [h.inverse_compatibility, neg_mul, add_mul, neg_inj]
    unfold u
    rw [ht b a]
    congr 2
    exact sum_congr rfl fun i _ => by rw [C.ginvComp_symm h.mem i b]
  unfold work
  simp only [d, sum_neg_distrib, sum_add_distrib, neg_neg]
  rw [sum_comm (f := fun a b => u b a)]
  rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [u, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun i k =>
    ∑ a, C.christoffel x k j i * (C.ginvComp x i a * T a k))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by
    rw [C.ginvComp_symm h.mem a i]; ring

/-- Covariant Maxwell stress on a spacetime chart. -/
def fieldStress (C : CoordinateMetric 3) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) := stress (C.gComp x) (C.ginvComp x) (F x)

/-- Total stress balance at an event. Each divergence uses its own
density, with the electromagnetic one already carrying the Gaussian 4π. -/
def conserved (C : CoordinateMetric 3) (T F : SpaceTime 3 → Tensor) (x : SpaceTime 3) : Prop :=
  ∀ j, 4 * Real.pi * transfer C T x j +
    (divergence (fun y => mixed (flux (weight C) C.ginvComp F y) (F y)) x j -
      4 * Real.pi * weight C x * work C x (fieldStress C F x) j) = 0

/-- The field density used in total balance is the densitised Hilbert
stress with one index raised, including its factor 4π. -/
theorem field_density (h : Regular C x) (i j : Idx) :
    mixed (flux (weight C) C.ginvComp F x) (F x) i j =
      4 * Real.pi * stressDensity C (fieldStress C F) x i j := by
  unfold stressDensity fieldStress flux
  rw [mixed_stress _ (C.gComp x) _ _ _ _ (C.ginvComp_symm h.mem) (C.sum_ginv_mul_g h.mem),
    mul_assoc (4 * Real.pi)]

/-- Stationary Maxwell action turns total stress conservation into the
Lorentz-force equation for matter. This includes non-cyclic components
and an arbitrary time-dependent regular metric. -/
theorem conserved_iff {A J : SpaceTime 3 → Form} {U : Set (SpaceTime 3)}
    (h : Regular C x) (hr : RegularAction U (weight C) C.ginvComp (field A) J)
    (ha : stationary U (weight C) C.ginvComp (field A) J)
    (hx : x ∈ U) (hd : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x)
    (T : SpaceTime 3 → Tensor) :
    conserved C T (field A) x ↔
      ∀ j, transfer C T x j = weight C x * Plasma.force (field A x) (J x) j := by
  have df (a b : Idx) : DifferentiableAt ℝ (fun y => field A y a b) x :=
    (deriv_differentiableAt a (hd b)).sub (deriv_differentiableAt b (hd a))
  unfold conserved
  refine forall_congr' fun j => ?_
  rw [balance_of_action hr ha hx hd j, metric_work h (field_skew A x) df]
  unfold fieldStress Plasma.force
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_right (show 4 * Real.pi ≠ 0 by positivity)]
  ring_nf

end PhyslibElectromagnetism.Curved.Gravity
