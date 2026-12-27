/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Work and passive bounds for tangential sheet transitions

Take peak phasors exp(+iωt) with normal +z pointing from left to right.
Use the same tangential axes on both sides. Scale H to h = −Z₀ ẑ × H
in V/m, where Z₀ is the positive free-space impedance. A travelling
component has h = ±Y E with real positive dimensionless admittance Y.
The two polarisations give n = 2. Additional orthogonal propagating
channels can also be included. Fluxes below are 2Z₀ times the mean
normal power density in W/m².

A local sheet relates the jumps hL−hR, EL−ER to both averaged fields.
The jumps can mix polarisations and electric and magnetic responses.
The proof requires passivity for all averages and imposes neither
diagonality nor reciprocity.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.Sheets

open scoped ComplexConjugate
open Finset

variable {n : ℕ}

/-- Positive-direction power scale for a wave of tangential amplitude a. -/
def flux (Y : Fin n → ℝ) (a : Fin n → ℂ) : ℝ :=
  ∑ j, Y j * Complex.normSq (a j)

/-- Real work pairing for averaged fields e,h and their dual jumps J,M. -/
def work (e h J M : Fin n → ℂ) : ℝ :=
  ∑ j, (conj (e j) * J j + conj (h j) * M j).re

/-- Average of two phasors. -/
def mean (a b : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (a+b)

/-- The electric and magnetic jumps perform exactly the missing flux
for arbitrary coherent inputs a,b and outgoing fields c,d. -/
theorem balance (Y Z : Fin n → ℝ) (a b c d : Fin n → ℂ) :
    let EL := fun j => a j + c j
    let ER := fun j => d j + b j
    let hL := fun j => (Y j : ℂ) * (a j - c j)
    let hR := fun j => (Z j : ℂ) * (d j - b j)
    work (fun j => mean (EL j) (ER j)) (fun j => mean (hL j) (hR j))
      (hL - hR) (EL - ER) =
      flux Y a + flux Z b - (flux Y c + flux Z d) := by
  dsimp only
  unfold work flux
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mean, Pi.sub_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- A passive constitutive law for the sheet cannot amplify the total
outgoing power. This includes simultaneous incidence from both sides. -/
theorem contraction (Y Z : Fin n → ℝ) (a b c d : Fin n → ℂ)
    (J M : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ))
    (passive : ∀ e h, 0 ≤ work e h (J e h) (M e h)) :
    let EL := fun j => a j + c j
    let ER := fun j => d j + b j
    let hL := fun j => (Y j : ℂ) * (a j - c j)
    let hR := fun j => (Z j : ℂ) * (d j - b j)
    let e := fun j => mean (EL j) (ER j)
    let h := fun j => mean (hL j) (hR j)
    hL - hR = J e h → EL - ER = M e h →
    flux Y c + flux Z d ≤ flux Y a + flux Z b := by
  intro EL ER hL hR e h hj hm
  have hb : work e h (hL - hR) (EL - ER) =
      flux Y a + flux Z b - (flux Y c + flux Z d) := balance Y Z a b c d
  rw [hj, hm] at hb
  exact sub_nonneg.mp (hb ▸ passive e h : 0 ≤ flux Y a + flux Z b - (flux Y c + flux Z d))

/-- With a single incident beam and identical media, any sheet with
continuous tangential E absorbs at most half the incident power. The
bound is attained at reflected field −a/2 and transmitted field a/2. -/
theorem electric_limit (Y : Fin n → ℝ) (hY : ∀ j, 0 ≤ Y j)
    (a c d : Fin n → ℂ) (continuity : d = a+c) :
    flux Y a ≤ 2 * (flux Y c + flux Y d) := by
  subst d
  unfold flux
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hp := mul_nonneg (hY j) (Complex.normSq_nonneg (a j + 2*c j))
  simp only [Pi.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at *
  linarith only [hp]

end PhyslibElectromagnetism.Sheets
