/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.HorizonFlux

/-!
# Horizon constraint of a helical Maxwell mode

Use two real quadratures F and G with dependence on mψ − ωv.
Their v derivatives are −ωG and ωF and their ψ derivatives are
mG and −mF. Only these derivative laws and the vacuum Maxwell
equations enter. No separated angular equation or gauge condition
is needed. The density derivative laws follow from stationarity and
axisymmetry of the actual inverse Kerr–Newman metric.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Superradiance
open SpaceTime Set Filter Rotating
open Ingoing (frame sum4)
open scoped SpaceTime Topology

local notation "V₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q h ω : ℝ} {m : ℤ} {F G : SpaceTime 3 → Tensor} {x : SpaceTime 3}

/-- One real quadrature of a source-free Maxwell field. The sign ε
is +1 for F relative to G and −1 for G relative to F. -/
structure Quadrature (M a Q ω : ℝ) (m : ℤ) (ε : ℝ) (F G : SpaceTime 3 → Tensor)
    (x : SpaceTime 3) : Prop where
  skew : ∀ y i j, F y i j = -F y j i
  diff : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x
  bianchi : closed F x
  vacuum : ∀ i, divergence (density M a Q F) x i = 0
  time : ∀ i j, ∂_ V₀ (fun y => F y i j) x = (-ω*ε)*G x i j
  azimuth : ∀ i j, ∂_ P₃ (fun y => F y i j) x = (m*ε)*G x i j

/-- The two real quadratures of a monochromatic Maxwell mode. -/
def Helical (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  Quadrature M a Q ω m 1 F G x ∧ Quadrature M a Q ω m (-1) G F x

/-- Regularity of the contravariant density follows from field
regularity, even at a root of Δ. -/
theorem density_diff (M Q : ℝ) (hx : Ingoing.regular a x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) (i j : Idx) :
    DifferentiableAt ℝ (fun y => density M a Q F y i j) x := by
  have dr := differentiableAt_coord R₁ x
  have du := differentiableAt_coord U₂ x
  have hs : DifferentiableAt ℝ (weight a) x :=
    (dr.pow 2).add ((du.pow 2).const_mul (a^2))
  have hi (i j : Idx) : DifferentiableAt ℝ (fun y => Ingoing.inverse M a Q y i j) x := by
    unfold Ingoing.inverse frame delta
    split_ifs <;> fun_prop (disch := first | exact hx.1 | exact mul_ne_zero hx.1 hx.2)
  unfold density flux raise
  apply hs.mul
  apply DifferentiableAt.fun_sum
  intro p _
  apply DifferentiableAt.fun_sum
  exact fun q _ => ((hi i p).mul (hi j q)).mul (hf p q)

private theorem along {f : SpaceTime 3 → ℝ} (hf : DifferentiableAt ℝ f x) (i : Idx) :
    HasDerivAt (fun t : ℝ => f (x+t • Lorentz.Vector.basis i)) (∂_ i f x) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x+t • Lorentz.Vector.basis i)
      (Lorentz.Vector.basis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Lorentz.Vector.basis i)).const_add x
  have h : HasFDerivAt f (fderiv ℝ f x) (x+(0 : ℝ) • Lorentz.Vector.basis i) := by
    simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hd

/-- Raising the indices and taking the metric density preserve the
phase law in either Killing coordinate. -/
theorem density_phase (M Q : ℝ) (hx : Ingoing.regular a x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x)
    {i : Idx} (hr : i ≠ R₁) (hu : i ≠ U₂) {c : ℝ}
    (hd : ∀ j k, ∂_ i (fun y => F y j k) x = c*G x j k) (j k : Idx) :
    ∂_ i (fun y => density M a Q F y j k) x = c*density M a Q G x j k := by
  let y (t : ℝ) := x+t • Lorentz.Vector.basis i
  have he (t : ℝ) : weight a (y t) = weight a x := by
    simp [weight,sigma,y,Lorentz.Vector.basis_apply,hr,hu]
  have hi (t : ℝ) : Ingoing.inverse M a Q (y t) = Ingoing.inverse M a Q x := by
    simp only [Ingoing.inverse,he]
    simp [y,Lorentz.Vector.basis_apply,hr,hu]
  have d (p q : Idx) :
      HasDerivAt (fun t => F (y t) p q) (c*G x p q) 0 := by
    rw [← hd p q]
    exact along (hf p q) i
  let g := Ingoing.inverse M a Q x
  have da (p q : Idx) := (d p q).const_mul (g j p*g k q)
  have db (p : Idx) := HasDerivAt.fun_sum (u := Finset.univ) (fun q _ => da p q)
  have dc := (HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => db p)).const_mul (weight a x)
  apply (along (density_diff M Q hx hf j k) i).unique
  change HasDerivAt (fun t => density M a Q F (y t) j k) _ _
  simp only [density, flux, hi, he, raise]
  apply dc.congr_deriv
  simp only [g,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Combination of v and ψ components forced by the Bianchi identity. -/
def covariantPart (ω : ℝ) (m : ℤ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  m*F x V₀ U₂ + ω*F x P₃ U₂

/-- Dual combination of the two radial densities from the sourced
Maxwell equation in vacuum. -/
def contravariantPart (M a Q ω : ℝ) (m : ℤ) (F : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  m*density M a Q F x R₁ P₃ - ω*density M a Q F x R₁ V₀

/-- The two first-order polar identities follow directly from the
two Maxwell laws. -/
theorem Quadrature.polar {ε : ℝ} (H : Quadrature M a Q ω m ε F G x)
    (hg : ∀ y i j, G y i j = -G y j i) (hx : Ingoing.regular a x) :
    ∂_ U₂ (fun y => F y V₀ P₃) x = ε * covariantPart ω m G x ∧
    ∂_ U₂ (fun y => density M a Q F y U₂ R₁) x = ε * contravariantPart M a Q ω m G x := by
  have hs (y : SpaceTime 3) (i j : Idx) :
      density M a Q G y i j = -density M a Q G y j i := by
    unfold density flux
    rw [raise_skew _ _ (hg y) i j,mul_neg]
  have hz : (fun y => density M a Q F y R₁ R₁) = fun _ => 0 := by
    funext y
    have e := raise_skew (Ingoing.inverse M a Q y) (F y) (H.skew y) R₁ R₁
    unfold density flux
    rw [show raise _ _ R₁ R₁ = 0 from (by linarith only [e]),mul_zero]
  constructor
  · have d := H.bianchi V₀ P₃ U₂
    rw [H.time,H.azimuth,hg x U₂ V₀] at d
    unfold covariantPart
    linear_combination d
  · have d := H.vacuum R₁
    rw [divergence,sum4,hz,deriv_const_at,
      density_phase M Q hx H.diff (by decide) (by decide) H.time,
      density_phase M Q hx H.diff (by decide) (by decide) H.azimuth,
      hs x V₀ R₁,hs x P₃ R₁] at d
    unfold contravariantPart
    linear_combination d

end PhyslibElectromagnetism.Curved.Superradiance
