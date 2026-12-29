/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Palatini
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First variation of Einstein–Hilbert gravity with a Maxwell field

Use the first-order action w(R − 2Λ)/(16π) − w Fᵢⱼ Fⁱʲ/(16π), with
w = √(−det g), signature (−,+,+,+), G = c = 1 and Gaussian charge.
The inverse metric and the affine connection can vary independently.
At a Levi-Civita background we derive the curvature boundary term,
the trace reversal and the Maxwell source, without assuming field equations.
The scalar calculation also applies to induced changes of connection
along metric paths whenever the indicated derivatives commute.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Gravity
open GeneralRelativity Finset
open scoped SpaceTime

/-- Componentwise contraction of two arrays with opposite variance. -/
def pair (D R : Tensor) := ∑ i, ∑ j, D i j * R i j

/-- Einstein–Hilbert density before dividing by 16π. The two array
arguments are the inverse metric and the Ricci tensor. -/
def einsteinHilbert (Λ : ℝ) (B R : Tensor) :=
  measureFactor B * (pair B R - 2 * Λ)

/-- Add the Maxwell density, holding the electromagnetic two-form fixed. -/
def coupled (Λ : ℝ) (B R F : Tensor) :=
  einsteinHilbert Λ B R / (16 * Real.pi) + lagrangian (measureFactor B) B F 0

/-- The geometric tensor G + Λg. -/
def geometry (C : CoordinateMetric 3) (Λ : ℝ) (x : SpaceTime 3) (i j : Idx) :=
  C.einsteinComp x i j + Λ * C.gComp x i j

/-- Difference between the geometric tensor and 8π times the Gaussian
Maxwell stress. -/
def residual (C : CoordinateMetric 3) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) (i j : Idx) :=
  geometry C Λ x i j - 8 * Real.pi * stress (C.gComp x) (C.ginvComp x) (F x) i j

/-- Unintegrated divergence in the connection variation. -/
def surface (C : CoordinateMetric 3) (L : Connection) (x : SpaceTime 3) :=
  ∑ k, ∂_ k (boundary C L k) x

variable {C : CoordinateMetric 3} {x : SpaceTime 3} {L : Connection}
  {B R : ℝ → Tensor} {D : Tensor}

/-- Both contributions to the variation of the Ricci scalar, including
the derivative of the connection inside Ricci. -/
theorem scalar_variation (hd : HasDerivAt B D 0)
    (hr : ∀ i j, HasDerivAt (fun s => R s i j) (deltaRicci C.christoffel L x i j) 0) :
    HasDerivAt (fun s => pair (B s) (R s))
      (pair D (R 0) + pair (B 0) (deltaRicci C.christoffel L x)) 0 := by
  simp only [pair, ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).fun_mul (hr i j)

/-- First variation for any inverse-metric direction D and connection
perturbation L at the specified event. The derivative of the Ricci
path can be supplied by `ricci_derivative` or `ricci_linear`. -/
theorem density_variation (h : Regular C x) (Λ : ℝ)
    (hb : B 0 = C.ginvComp x) (hd : HasDerivAt B D 0)
    (h₀ : R 0 = C.ricciComp x)
    (hr : ∀ i j, HasDerivAt (fun s => R s i j) (deltaRicci C.christoffel L x i j) 0)
    (hl : ∀ a i j, DifferentiableAt ℝ (fun y => L y a i j) x) :
    HasDerivAt (fun s => einsteinHilbert Λ (B s) (R s))
      (weight C x * pair D (geometry C Λ x) + surface C L x) 0 := by
  have neg : (Matrix.of (B 0)).det < 0 := hb.symm ▸ h.negative
  have hw := (volume_diff neg).hasFDerivAt.comp_hasDerivAt 0 hd
  have hw' : HasDerivAt (fun s => measureFactor (B s))
      (-weight C x / 2 * pair D (C.gComp x)) 0 := by
    apply hw.congr_deriv
    rw [volume_variation neg, hb, h.inverse]
    simp only [pair, weight]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [C.gComp_symm x j i]
  have hs := scalar_variation (C := C) (L := L) (x := x) hd hr
  have he : weight C x * pair (C.ginvComp x) (deltaRicci C.christoffel L x) =
      surface C L x := by
    rw [surface, ← palatini h hl]
    simp only [pair, weighted, mul_sum, mul_assoc]
  have hg : pair D (geometry C Λ x) = pair D (C.ricciComp x) -
      C.ricciScalar x / 2 * pair D (C.gComp x) + Λ * pair D (C.gComp x) := by
    simp only [geometry, pair, CoordinateMetric.einsteinComp_def, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply (hw'.fun_mul (hs.sub_const (2*Λ))).congr_deriv
  rw [hb, h₀, hg, ← he]
  change _ * (C.ricciScalar x - 2*Λ) + weight C x * _ = _
  ring

/-- Rank-one metric test with arbitrary real multiplier. Such tests
span the symmetric inverse-metric directions. -/
def metricPath (B : Tensor) (v : Form) (u s : ℝ) : Tensor :=
  fun i j => B i j + (s * u) * (v i * v j)

/-- The metric and connection terms of the coupled action at a single
event. Both variations occur on the same path. -/
theorem coupled_variation (h : Regular C x) (Λ : ℝ) (F : SpaceTime 3 → Tensor)
    (hf : ∀ i j, F x i j = -F x j i) (v : Form) (u : ℝ)
    (hl : ∀ a i j, DifferentiableAt ℝ (fun y => L y a i j) x) :
    HasDerivAt (fun s => coupled Λ (metricPath (C.ginvComp x) v u s)
      (ricci (C.christoffel + s • L) x) (F x))
      ((u * weight C x * quadratic v (residual C Λ F x) + surface C L x) / (16 * Real.pi)) 0 := by
  have hb : metricPath (C.ginvComp x) v u 0 = C.ginvComp x := by
    funext i j
    simp [metricPath]
  have hd : HasDerivAt (metricPath (C.ginvComp x) v u)
      (fun i j => u * (v i * v j)) 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa [metricPath] using ((((hasDerivAt_id' (0 : ℝ)).mul_const u).mul_const
      (v i * v j)).const_add (C.ginvComp x i j))
  have hg := density_variation (R := fun s => ricci (C.christoffel + s • L) x)
    (L := L) h Λ hb hd (by simp [ricci_christoffel]) (ricci_linear h L hl) hl
  have hm := (hilbert_stress _ _ v h.negative hf).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).mul_const u) (by simp)
  have eq : quadratic v (residual C Λ F x) =
      quadratic v (geometry C Λ x) -
      8 * Real.pi * quadratic v (stress (C.gComp x) (C.ginvComp x) (F x)) := by
    simp only [quadratic, residual, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have ec : pair (fun i j => u * (v i * v j)) (geometry C Λ x) =
      u * quadratic v (geometry C Λ x) := by simp only [pair, quadratic, mul_sum, mul_assoc]
  apply ((hg.div_const (16 * Real.pi)).fun_add hm).congr_deriv
  rw [eq, ec, h.inverse]
  unfold weight
  field_simp
  ring

end PhyslibElectromagnetism.Curved.Gravity
