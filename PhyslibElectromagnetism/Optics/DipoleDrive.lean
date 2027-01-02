/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Maxwell3D
public import PhyslibElectromagnetism.Optics.Microscopic
public import PhyslibElectromagnetism.Optics.Detection

/-!
# From a planar Maxwell field to a driven two-level atom

A stationary test atom samples a prescribed electric field, without
back-reaction. The dipole d is in C m, electric field in V/m, ℏ in J s.
We use the lab-frame two-level Hamiltonian of Microscopic. The phase
origin makes the projection of the sine quadrature vanish. For example,
a linearly polarised wave can be sampled at a crest at t = 0.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Laser.Microscopic

open Maxwell3D Set Complex
local notation "Vec" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => Space 3 → Vec

/-- In the two tangential directions the resonant dipole energy is this
signed projection in joules. The longitudinal component is unrestricted. -/
def tangential (d v : Vec) : ℝ := d 0*v 0 + d 1*v 1

private theorem projection (d v : Vec) (h : v 2 = 0) :
    inner ℝ d v = tangential d v := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, h, tangential, mul_comm]

/-- The lab-frame excitation probability of an initially excited atom
follows the resonant doublet law to the stated accuracy. Three-dimensional
Maxwell laws remove the longitudinal dipole term for either polarisation.
This assumes a closed two-level atom and a prescribed harmonic drive. -/
theorem maxwell_excitation {ε μ ω ℏ T : ℝ} {A B C D : Field} {x : Space 3}
    (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : 0 < ω) (hℏ : 0 < ℏ) (ht : 0 ≤ T)
    (h : laws ε μ (instant ω A B) (instant ω C D) x)
    (pa : planar A x) (pb : planar B x) (pc : planar C x) (pd : planar D x)
    {d : Vec} (hs : tangential d (B x) = 0)
    {ψ : ℝ → Fin 2 → ℂ} (ha : ψ 0 0 = 1) (hy : ψ 0 1 = 0)
    (sch : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt ψ v t ∧
      (I * ℏ) • v = (hamiltonian ℏ ω d (instant ω A B t x)).mulVec (ψ t)) :
    let b := tangential d (A x)/(2*ℏ)
    |‖ψ T 0‖ ^ 2 - Real.cos (b*T) ^ 2| ≤ (4 * |b| + 6 * b^2 * T) / ω := by
  obtain ⟨a,b,_,_⟩ := transverse hε hμ hω.ne' h pa pb pc pd
  rw [← projection d _ a]
  apply excitation_error (a := fun t => ψ t 0) (y := fun t => ψ t 1) hω ht _ ha hy
  intro t ht
  obtain ⟨v,dv,eq⟩ := sch t ht
  exact of_schrodinger hℏ ((projection d _ b).trans hs) dv eq

/-- A constant phase choice on the second level identifies each resonant
Jaynes–Cummings block with the rotating generator. This identifies the
equations at matching coupling g√N, without identifying a classical
drive with a quantum state of the radiation field. -/
theorem rotating_of_doublet {g : ℝ} {N : ℕ} {x y : ℝ → ℂ}
    (h : Detection.Coupled g N x y) (t : ℝ) :
    Rotating (g * Real.sqrt N) x (fun s => I * y s) t := by
  obtain ⟨dx,dy⟩ := h t
  constructor
  · convert dx using 1
    ring
  · convert dy.const_mul I using 1
    linear_combination (↑(g * Real.sqrt N) * x t) * I_sq

end PhyslibElectromagnetism.Laser.Microscopic
