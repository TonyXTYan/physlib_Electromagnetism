/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Radiation.Dipole
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Transverse radiation from equivalent surface currents

Take peak phasors exp(+iωt) in a homogeneous lossless exterior with
positive impedance Z. Let u be the unit ray. The far-field integral
uses the electric current n × (Z H) and magnetic current −n × E with
outward surface normal n. After applying the common Fourier factors,
J and M denote one real quadrature of their integrals in matching
units. The shared spherical factor −ik exp(−ikr)/(4πr) is suppressed.

The radiation formula is an input. These results establish its vector
and flux properties, without assuming a particular surface mesh.
-/

@[expose] public section
noncomputable section

namespace PhyslibElectromagnetism.NearFar

open Matrix
local notation "Vec" => Fin 3 → ℝ

/-- One quadrature of the electric radiation vector. -/
def radiation (u J M : Vec) : Vec := Dipole.transverse J u - u ⨯₃ M

/-- The ray carries no longitudinal electric component. -/
theorem transverse (u J M : Vec) (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ radiation u J M = 0 := by
  rw [radiation, dotProduct_sub, dot_self_cross, sub_zero, dotProduct_comm]
  exact Dipole.perpendicular J u hu

/-- Each quadrature of E and Z H = u × E has equal squared magnitude,
and its Poynting vector is parallel to the ray. Add the two quadrature
fluxes and divide by 2Z for the time average. -/
theorem radiated_flux (u J M : Vec) (hu : u ⬝ᵥ u = 1) :
    let E := radiation u J M
    let h := u ⨯₃ E
    h ⬝ᵥ h = E ⬝ᵥ E ∧ E ⨯₃ h = (E ⬝ᵥ E) • u := by
  intro E h
  have he : u ⬝ᵥ E = 0 := transverse u J M hu
  unfold h
  rw [cross_dot_cross, cross_cross_eq_smul_sub_smul', hu, he]
  simp

/-- For the equivalent currents of an outward normal plane wave with
Z H = n × E the two terms reinforce on the forward ray and cancel on
the reverse ray. This fixes the relative sign of the magnetic current. -/
theorem huygens_pair (n E : Vec) (hn : n ⬝ᵥ n = 1) (he : n ⬝ᵥ E = 0) :
    let J := n ⨯₃ (n ⨯₃ E)
    let M := -(n ⨯₃ E)
    radiation n J M = -E - E ∧ radiation (-n) J M = 0 := by
  have h : n ⨯₃ (n ⨯₃ E) = -E := by
    rw [cross_cross_eq_smul_sub_smul', hn, he, zero_smul, one_smul, zero_sub]
  have he' : E ⬝ᵥ n = 0 := by rw [dotProduct_comm, he]
  dsimp only [radiation, Dipole.transverse]
  simp only [h, map_neg, LinearMap.neg_apply, neg_dotProduct, dotProduct_neg, he',
    neg_zero, zero_smul, sub_zero, neg_neg, sub_self, and_self]

end PhyslibElectromagnetism.NearFar
