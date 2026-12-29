/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Charged
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The interior history term as a Maxwell field

Hold the worldline and proper-time cut t fixed when varying the field
point x. The input kernel is the smooth interior potential per unit
charge, already contracted with the velocity at the source point.
For a retarded electromagnetic Green bitensor this is
Kⱼ(x,s) = Gⱼₖ′(x,y(s)) uᵏ′(s). No existence or field equation for the
Green bitensor is assumed by the calculus below.

Integrable domination of the field-point derivative justifies taking
the exterior derivative inside the past integral. The source endpoint
is excluded. There is no light-cone boundary variation in this term.
The charge enters twice, once at emission and once in the Lorentz force.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.SelfForce
open MeasureTheory Filter Set Charged
open scoped SpaceTime Topology

/-- A source-contracted interior potential as a function of the field
point and past proper time. -/
abbrev Kernel := SpaceTime 3 → ℝ → Form

/-- History potential for a fixed proper-time cut, per unit charge. -/
def history (K : Kernel) (t : ℝ) (x : SpaceTime 3) (j : Idx) :=
  ∫ s in Iio t, K x s j

/-- Lorentz force covector of the interior history field. -/
def tail (q : ℝ) (K : Kernel) (t : ℝ) (x : SpaceTime 3) (u : Form) (i : Idx) :=
  q^2 * contract u (field (history K t) x i)

/-- Fréchet derivative in the field point. -/
def gradient (K : Kernel) (j : Idx) (x : SpaceTime 3) (s : ℝ) :=
  fderiv ℝ (fun y => K y s j) x

/-- Absolute convergence of each history potential at x and a common
integrable bound for its spatial and temporal derivatives nearby. -/
def Dominated (K : Kernel) (t : ℝ) (x : SpaceTime 3) : Prop :=
  let μ := volume.restrict (Iio t)
  ∀ j, Integrable (fun s => K x s j) μ ∧
    (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun s => K y s j) μ) ∧
    AEStronglyMeasurable (gradient K j x) μ ∧
    ∃ U ∈ 𝓝 x, ∃ B : ℝ → ℝ, Integrable B μ ∧
      ∀ᵐ s ∂μ, ∀ y ∈ U, DifferentiableAt ℝ (fun z => K z s j) y ∧
        ‖gradient K j y s‖ ≤ B s

variable {K : Kernel} {x : SpaceTime 3} {t : ℝ}

/-- Differentiation under the history integral in each coordinate
direction, including integrability of the derivative. -/
theorem history_derivative (h : Dominated K t x) (i j : Idx) :
    let d := fun s => ∂_ i (fun y => K y s j) x
    IntegrableOn d (Iio t) ∧
      ∂_ i (fun y => history K t y j) x = ∫ s in Iio t, d s := by
  obtain ⟨hi, hm, hg, U, hu, B, hb, hd⟩ := h j
  have hgi : IntegrableOn (gradient K j x) (Iio t) :=
    hb.mono' hg (hd.mono fun _ hs => (hs x (mem_of_mem_nhds hu)).2)
  have e := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => K y s j) (F' := gradient K j) hu hm hi hg
    (hd.mono fun s hs y hy => (hs y hy).2) hb
    (hd.mono fun s hs y hy => (hs y hy).1.hasFDerivAt)
  have g := hgi.apply_continuousLinearMap (Lorentz.Vector.basis i)
  refine ⟨g, ?_⟩
  simp only [history, SpaceTime.deriv_eq, e.fderiv]
  exact ContinuousLinearMap.integral_apply hgi _

/-- The history field is the past integral of the antisymmetrised
field-point derivative, including its physical sign. -/
theorem history_field (h : Dominated K t x) (i j : Idx) :
    field (history K t) x i j =
      ∫ s in Iio t, field (fun y => K y s) x i j := by
  obtain ⟨hf, he⟩ := history_derivative h i j
  obtain ⟨hg, hh⟩ := history_derivative h j i
  simp only [field, curl, he, hh, integral_sub hf hg]

/-- Integral representation of the tail force. -/
theorem tail_eq (q : ℝ) (h : Dominated K t x) (u : Form) (i : Idx) :
    tail q K t x u i = q^2 * ∫ s in Iio t, contract u (field (fun y => K y s) x i) := by
  have hi (j : Idx) : IntegrableOn
      (fun s => u j * field (fun y => K y s) x i j) (Iio t) :=
    ((history_derivative h i j).1.sub (history_derivative h j i).1).const_mul _
  simp only [tail, contract, history_field h, integral_finsetSum _ (fun j _ => hi j),
    integral_const_mul]

/-- The force depends only on the interior past. Changing the kernel
at coincidence or in the future leaves it invariant. -/
theorem causal {L : Kernel} (q : ℝ) (u : Form) (h : ∀ y s, s < t → K y s = L y s) :
    tail q K t x u = tail q L t x u := by
  have he : history K t = history L t := by
    funext y j
    exact setIntegral_congr_fun measurableSet_Iio fun s hs => congrFun (h y s hs) j
  unfold tail
  rw [he]

/-- The history term is orthogonal to the velocity by antisymmetry.
This uses the same contraction as the charged-particle action. -/
theorem tail_orthogonal (q : ℝ) (K : Kernel) (t : ℝ) (x : SpaceTime 3) (u : Form) :
    contract u (tail q K t x u) = 0 := by
  have he := congrArg (q^2 * ·) (Charged.orthogonal (history K t) x u)
  simpa only [contract, tail, Finset.mul_sum, mul_zero, mul_left_comm (q^2)] using he

end PhyslibElectromagnetism.Curved.SelfForce
