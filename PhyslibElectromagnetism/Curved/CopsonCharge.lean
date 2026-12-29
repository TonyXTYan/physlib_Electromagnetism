/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.Copson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The Gauss charges of the Copson field

The static test charge is on the axis at areal radius b > 2M.
Integrate the outward electric flux exactly on either side of b,
using z = cos θ. The inner flux fixes the homogeneous correction
uniquely within the Coulomb family. The outer charge then agrees
with q. The flux jump is a source check without assigning a value
to the field at the particle.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Copson

variable {M b r z q c : ℝ}

/-- Enclosed charge, the sphere integral of Fᵣₜ r² dΩ divided by 4π.
The azimuthal integral has already supplied a factor of 2π. -/
def enclosed (M b q c r : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1, radial M b q c r z) / 2

private def primitive (M b q c r z : ℝ) :=
  q/b * (r * (((r-M)-(b-M)*z) / D M b r z) - D M b r z + c*z)

private theorem primitive_z (q c : ℝ) (h : 0 < square M b r z) :
    HasDerivAt (primitive M b q c r) (radial M b q c r z) z := by
  have hd := D_ne h
  have hR := (((hasDerivAt_id' z).const_mul (b-M)).const_sub (r-M)).fun_div (D_z h) hd
  have he : (-(b-M)*D M b r z - ((r-M)-(b-M)*z) * (-kernel M b r z)) /
      D M b r z ^ 2 = -(b*(b-2*M)*((b-M)-(r-M)*z) / D M b r z ^ 3) := by
    unfold kernel
    field_simp
    rw [D_sq h]
    unfold N square
    ring
  apply ((((hR.const_mul r).sub (D_z h)).add
    ((hasDerivAt_id' z).const_mul c)).const_mul (q/b)).congr_deriv
  simp only [mul_one, he, radial]
  ring

/-- The radial flux is continuous in z up to either pole away from
the source. This also determines the polar limits of the force. -/
theorem continuous_radial (q c : ℝ) (h : 0 < square M b r z) :
    ContinuousAt (radial M b q c r) z := by
  have hn : ContinuousAt (N M b r) z := by unfold N; fun_prop
  have hd := (D_z h).continuousAt
  unfold radial kernel
  exact continuousAt_const.mul (((hn.div hd (D_ne h)).add continuousAt_const).sub
    (continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
      (hd.pow 3) (pow_ne_zero 3 (D_ne h)))))

private theorem gauss (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < r) (hs : r ≠ b) :
    enclosed M b q c r = (primitive M b q c r 1 - primitive M b q c r (-1)) / 2 := by
  have h (z : ℝ) (hz : z ∈ Set.uIcc (-1 : ℝ) 1) : 0 < square M b r z := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    exact positive hm hb hr hz.2 (Or.inl hs)
  have hc : ContinuousOn (radial M b q c r) (Set.uIcc (-1 : ℝ) 1) :=
    fun z hz => (continuous_radial q c (h z hz)).continuousWithinAt
  unfold enclosed
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => primitive_z q c (h z hz)) hc.intervalIntegrable]

/-- Along the source axis the denominator is exactly |r−b|. -/
theorem axis (M b r : ℝ) : D M b r 1 = |r-b| := by
  rw [D, show square M b r 1 = (r-b)^2 by unfold square; ring, Real.sqrt_sq_eq_abs]

private theorem antipode (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < r) :
    D M b r (-1) = r+b-2*M := by
  rw [D, show square M b r (-1) = (r+b-2*M)^2 by unfold square; ring,
    Real.sqrt_sq (by linarith)]

/-- Charge measured on every inner sphere. The uncorrected Copson
solution has spurious charge −qM/b on this side. -/
theorem inner (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) (hr : 2*M < r) (hs : r < b) :
    enclosed M b q c r = q/b * (c-M) := by
  rw [gauss q c hm hb hr hs.ne]
  unfold primitive
  rw [axis, abs_of_neg (by linarith), antipode hm hb hr]
  have h₁ : r+b-2*M ≠ 0 := by linarith
  have h₂ : r-b ≠ 0 := by linarith
  have h₃ : b ≠ 0 := by linarith
  rw [show (r-M)-(b-M)*(-1) = r+b-2*M by ring, div_self h₁]
  field_simp
  ring

/-- Charge measured on every outer sphere. -/
theorem outer (q c : ℝ) (hm : 0 < M) (hb : 2*M < b) (hr : b < r) :
    enclosed M b q c r = q/b * (c-M+b) := by
  rw [gauss q c hm hb (hb.trans hr) hr.ne']
  unfold primitive
  rw [axis, abs_of_pos (by linarith), antipode hm hb (hb.trans hr)]
  have h₁ : r+b-2*M ≠ 0 := by linarith
  have h₂ : r-b ≠ 0 := by linarith
  have h₃ : b ≠ 0 := by linarith
  rw [show (r-M)-(b-M)*(-1) = r+b-2*M by ring, div_self h₁]
  field_simp
  ring

/-- The field carries precisely the source charge across the jump,
independently of any background monopole. -/
theorem jump (q c : ℝ) {s : ℝ} (hm : 0 < M) (hb : 2*M < b)
    (hr : 2*M < r) (hs : r < b) (ht : b < s) :
    enclosed M b q c s - enclosed M b q c r = q := by
  rw [outer q c hm hb ht, inner q c hm hb hr hs]
  have hn : b ≠ 0 := by linarith
  field_simp
  ring

/-- A neutral hole or an outer flux equal to q each independently
select the Linet correction c = M within this family, for q ≠ 0. -/
theorem neutral_iff {s : ℝ} (hm : 0 < M) (hb : 2*M < b) (hq : q ≠ 0)
    (hr : 2*M < r) (hs : r < b) (ht : b < s) :
    (enclosed M b q c r = 0 ↔ c = M) ∧ (enclosed M b q c s = q ↔ c = M) := by
  have he : enclosed M b q c r = 0 ↔ c = M := by
    rw [inner q c hm hb hr hs, mul_eq_zero, or_iff_right
      (div_ne_zero hq (by linarith)), sub_eq_zero]
  refine ⟨he, ?_⟩
  rw [← he]
  have hj := jump q c hm hb hr hs ht
  constructor <;> intro h <;> linarith

/-- The corrected potential on the horizon is independent of latitude. -/
theorem equipotential (q : ℝ) (hm : 0 < M) (hb : 2*M < b) (hz : z ≤ 1) :
    scalar M b q M (2*M) z = q/b := by
  have hp : 0 < b-M-M*z := by nlinarith
  have h : D M b (2*M) z = b-M-M*z := by
    rw [D, show square M b (2*M) z = (b-M-M*z)^2 by unfold square; ring,
      Real.sqrt_sq hp.le]
  unfold scalar kernel N
  rw [h]
  field_simp
  ring

end PhyslibElectromagnetism.Curved.Copson
