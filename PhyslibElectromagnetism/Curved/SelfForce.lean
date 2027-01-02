/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.TailField
public import PhyslibElectromagnetism.Curved.RadiationReaction
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.Ring

/-!
# Local and history terms of electromagnetic reaction

Use c = G = 1, Gaussian charge q and signature (−,+,+,+). The
DeWitt–Brehme–Hobbs decomposition has a projected proper-time
derivative of the acceleration, a projected Ricci term and a
retarded history integral. The decomposition is a physical model
here. The calculations establish its mass-shell compatibility, flat
limit and the integral representation of the history contribution.
They do not construct a general retarded Green function.

We work with covectors. This lets us keep both indices of the
Ricci tensor and the field strength down, as in the action.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SelfForce
open GeneralRelativity Charged
open scoped SpaceTime

/-- Spatial projection of a covector in the observer's proper frame. -/
def project (g : Tensor) (u w : Form) (i : Idx) :=
  w i + lower g u i * contract u w

/-- Covariant proper-time derivative of a differentiable vector along
a worldline with tangent u at the event x. -/
def rate (C : CoordinateMetric 3) (x : SpaceTime 3) (u : Form)
    (v : ℝ → Form) (t : ℝ) (i : Idx) :=
  deriv (fun s => v s i) t +
    ∑ j, ∑ k, C.christoffel x i j k * u j * v t k

/-- Acceleration of a worldline from its proper-time velocity. -/
def acceleration (C : CoordinateMetric 3) (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) :=
  rate C (y t) (v t) v t

/-- Covariant jerk obtained by differentiating the acceleration. -/
def jerk (C : CoordinateMetric 3) (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) :=
  rate C (y t) (v t) (acceleration C y v) t

/-- The projected local terms for proper-time velocity u and
contravariant jerk j. The curvature term carries the Hobbs coefficient. -/
def localPart (q : ℝ) (g Ric : Tensor) (u j : Form) (i : Idx) :=
  RadiationReaction.coefficient q * project g u (lower g j) i +
    q^2/3 * project g u (lower Ric u) i

/-- Local terms plus the Lorentz force of the interior history field.
The worldline is parametrised by proper time with velocity v. -/
def reaction (C : CoordinateMetric 3) (q : ℝ) (K : Kernel)
    (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) (i : Idx) :=
  localPart q (C.gComp (y t)) (C.ricciComp (y t)) (v t) (jerk C y v t) i +
    tail q K t (y t) (v t) i

variable {u : Form} {g : Tensor}

/-- The same contraction represents both a lowered vector and a
bilinear form. -/
theorem lower_eq (g : Tensor) (u v : Form) :
    contract u (lower g v) = pair g u v := by
  simp only [contract, lower, pair, Finset.mul_sum, mul_assoc]

/-- The unit normalisation removes the temporal component. -/
theorem project_orthogonal (h : pair g u u = -1) (w : Form) :
    contract u (project g u w) = 0 := by
  calc
    _ = contract u w + contract u (lower g u) * contract u w := by
      simp only [contract, project, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    _ = 0 := by rw [lower_eq, h]; ring

/-- Any covector parallel to the normal is annihilated. -/
theorem project_parallel (h : pair g u u = -1) {w : Form} (c : ℝ)
    (he : ∀ i, w i = c * lower g u i) :
    project g u w = 0 := by
  have hc : contract u w = c * contract u (lower g u) := by
    simp only [contract, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext i
  rw [project, hc, lower_eq, h, he]
  simp
  ring

/-- Both the local and history contributions preserve the mass shell
for a normalised proper-time velocity. -/
theorem orthogonal (C : CoordinateMetric 3) (q : ℝ) (K : Kernel) (y : ℝ → SpaceTime 3)
    (v : ℝ → Form) (t : ℝ) (h : pair (C.gComp (y t)) (v t) (v t) = -1) :
    contract (v t) (reaction C q K y v t) = 0 := by
  let f := project (C.gComp (y t)) (v t) (lower (C.gComp (y t)) (jerk C y v t))
  let g := project (C.gComp (y t)) (v t) (lower (C.ricciComp (y t)) (v t))
  have hf : contract (v t) f = 0 := project_orthogonal h _
  have hg : contract (v t) g = 0 := project_orthogonal h _
  calc
    _ = RadiationReaction.coefficient q * contract (v t) f +
        q^2/3 * contract (v t) g + contract (v t) (tail q K t (y t) (v t)) := by
      simp only [contract, reaction, localPart, f, g, mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hf, hg, tail_orthogonal]; ring

/-- In an inertial Minkowski chart the local terms reduce exactly to
the lowered Lorentz–Abraham–Dirac force. The jerk contraction follows
by differentiating the unit-velocity relation in RadiationReaction. -/
theorem minkowski (q : ℝ) {v a : ℝ → Form} {t : ℝ} {j : Form}
    (h : RadiationReaction.ProperAt v a t) (hj : ∀ i, HasDerivAt (fun s => a s i) (j i) t) :
    localPart q Fluid.eta 0 (v t) j =
      lower Fluid.eta (RadiationReaction.reaction q (v t) (a t) j) := by
  have he : contract (v t) (lower Fluid.eta j) = -RadiationReaction.mink (a t) (a t) := by
    rw [lower_eq]
    exact RadiationReaction.jerk_projection h hj
  have hz : lower 0 (v t) = 0 := by funext i; simp [lower]
  funext i
  rw [localPart, project, he, hz]
  simp only [project, Pi.zero_apply, contract, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [lower, RadiationReaction.reaction, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end PhyslibElectromagnetism.Curved.SelfForce
