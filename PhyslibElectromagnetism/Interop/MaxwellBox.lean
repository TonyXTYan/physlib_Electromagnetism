/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MaxwellLean.Examples
import MaxwellLean.PhyslibBridge
import PhyslibAlpha.Electromagnetism.BoxChargeConservation

/-!
# Charge balance for the corrected Maxwell equations

At rest, MaxwellLean converts Maxwell's corrected system to Physlib's SI
conventions with μ₀ = 4πμ and ε₀ = 1/k. PhyslibAlpha then gives the flux of
conduction current across the outward-oriented faces of a coordinate box.
No exchange of a derivative and an integral is needed.
-/

open Maxwell Maxwell.PhyslibBridge MeasureTheory
open scoped ContDiff Time

namespace PhyslibElectromagnetism.Interop

/-- The corrected rest-frame equations imply a balance of conduction current on
a coordinate box. The charge derivative is taken inside the integral. -/
theorem maxwell1873_box_current (M : Maxwell.Maxwell1873)
    (hrest : M.v = 0) (hμ : 0 < M.μ) (hk : 0 < M.k)
    (hA : M.A.ContDiff ∞) (hΨ : ContDiff ℝ ∞ M.Ψ)
    (he : ContDiff ℝ ∞ M.e) (hJ : M.J.ContDiff ∞)
    (t : Time) (a b : Fin 3 → ℝ) (hle : a ≤ b) :
    let c := (freeSpace M.μ M.k hμ hk).c
    (toLorentzCurrent c M.e M.J).boxOutwardCurrent c t a b =
      - ∫ x in Set.Icc a b, ∂ₜ (fun s => toP M.e s ⟨x⟩) t := by
  have h := (M.isExtrema hrest hμ hk hA hΨ he hJ).1
  simpa only [toLorentzCurrent_chargeDensity] using
    Electromagnetism.ThreeDimension.boxOutwardCurrent_eq _ _ t a b hle h
      (toEMPotential_contDiff _ hΨ hA) (toLorentzCurrent_contDiff _ he hJ)

namespace ChargedBox

noncomputable section

/-- Spatially uniform charge density in the example. -/
def charge (X : Maxwell.Spacetime) : ℝ := Real.exp X.1
/-- The x component of the electric field for the example. -/
def ux (X : Maxwell.Spacetime) : ℝ := charge X * X.2.1

private lemma pd_charge (v X : Maxwell.Spacetime) : pd v charge X = charge X * v.1 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) X).fst.exp
  unfold pd
  rw [show charge = fun Y : Maxwell.Spacetime => Real.exp (id Y).1 from rfl, h.fderiv]
  simp

private lemma pd_ux (v X : Maxwell.Spacetime) :
    pd v ux X = charge X * v.2.1 + X.2.1 * (charge X * v.1) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) X)
  unfold pd ux charge
  change fderiv ℝ ((fun Y : Maxwell.Spacetime => Real.exp (id Y).1) * fun Y => (id Y).2.1) X v = _
  rw [(h.fst.exp.mul h.snd.fst).fderiv]
  simp

private lemma smooth_charge : ContDiff ℝ ∞ charge := by
  unfold charge
  fun_prop
private lemma smooth_ux : ContDiff ℝ ∞ ux := by
  unfold ux charge
  fun_prop

/-- A smooth solution at rest with μ = k = ρ = 1, charge density exp(t) and
current (−x exp(t), 0, 0). The sign follows the printed resistance equation
E = −ρ J. This example tests charge balance, without a passivity assumption. -/
def model : Maxwell1873 := { Maxwell1873.vacuum with
  F := -ux
  F_smooth := smooth_ux.neg.of_le (by simp)
  P := ux
  ρ := 1
  p := -ux
  f := ux
  e := charge
  eqB_β := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dz, pd_neg, pd_ux, eZ]
  eqB_γ := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dy, pd_neg, pd_ux, eY]
  eqD_P := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dt, pd_neg, pd_ux, eT, ux, mul_comm]
  eqA_p := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dt, pd_ux, eT, ux, mul_comm]
  eqE_P := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqF_P := fun X => by simp
  eqF_Q := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqF_R := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqG' := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dx, pd_ux, eX] }

/-- The growing charge in the unit cube corresponds to a negative outward current. -/
theorem cube (t : Time) :
    let c := (freeSpace model.μ model.k one_pos one_pos).c
    (toLorentzCurrent c model.e model.J).boxOutwardCurrent c t 0 1 = -Real.exp t.val := by
  have h := maxwell1873_box_current model rfl one_pos one_pos
    ⟨smooth_ux.neg, contDiff_const, contDiff_const⟩ contDiff_const smooth_charge
    ⟨smooth_ux.neg, contDiff_const, contDiff_const⟩ t 0 1 (fun _ => zero_le_one)
  dsimp only at h ⊢
  rw [h]
  have hd : Differentiable ℝ model.e := smooth_charge.differentiable (by simp)
  simp_rw [dt_toP hd]
  change -∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, toP (dt charge) t ⟨x⟩ = _
  simp [toP, dt, pd_charge, charge, pt_eq, eT, Measure.real, Real.volume_Icc_pi]

end
end ChargedBox
end PhyslibElectromagnetism.Interop
