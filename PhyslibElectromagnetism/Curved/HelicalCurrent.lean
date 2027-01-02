/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.HelicalBalance

/-!
# Source-free stress transport in a rotating exterior

The stress obtained by summing the two quadratures is invariant in
v and ψ. Its stationary energy balance reduces to a two-dimensional
divergence equation in r and u. In particular the polar flux must
be included before integrating in latitude.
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

/-- The two-quadrature stress density. -/
def current (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) (i j : Idx) :=
  mixed (density M a Q F x) (F x) i j + mixed (density M a Q G x) (G x) i j

private theorem symmetric (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :
    (∑ i, ∑ k, density M a Q F x i k * G x i k) =
      ∑ i, ∑ k, density M a Q G x i k * F x i k := by
  let g := Ingoing.inverse M a Q x
  let L (T V : Tensor) (i j : Idx × Idx) := weight a x *
    (g i.1 j.1 * g i.2 j.2 * T j.1 j.2) * V i.1 i.2
  have e (T V : SpaceTime 3 → Tensor) :
      (∑ i, ∑ k, density M a Q T x i k * V x i k) =
        ∑ i, ∑ j, L (T x) (V x) i j := by
    simp only [density, flux, raise, Fintype.sum_prod_type, L, g, Finset.sum_mul, Finset.mul_sum]
  rw [e,e,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [L,g]
  rw [(Ingoing.symmetry M a Q x i.1 j.1).2, (Ingoing.symmetry M a Q x i.2 j.2).2]
  ring

/-- Each quadrature separately carries a conserved stationary
energy current. Geometry work cancels by symmetry of the inverse. -/
theorem Quadrature.conserved {ε : ℝ} (p : Quadrature M a Q ω m ε F G x)
    (hx : Ingoing.regular a x) :
    divergence (fun y => mixed (density M a Q F y) (F y)) x V₀ = 0 := by
  have hs (i k : Idx) : density M a Q F x i k = -density M a Q F x k i := by
    unfold density flux
    rw [raise_skew _ _ (p.skew x) i k,mul_neg]
  rw [balance p.bianchi p.skew hs p.diff (density_diff M Q hx p.diff)]
  have hp := density_phase M Q hx p.diff (by decide) (by decide) p.time
  have e (i k : Idx) : density M a Q F x i k * ((-ω*ε)*G x i k) =
      -ω*ε*(density M a Q F x i k * G x i k) := by ring
  have f (i k : Idx) : -ω*ε*density M a Q G x i k * F x i k =
      -ω*ε*(density M a Q G x i k * F x i k) := by ring
  simp only [p.vacuum,zero_mul,Finset.sum_const_zero,zero_add,geometryWork,hp,p.time,e,f,
    ← Finset.mul_sum,symmetric M a Q F G x,sub_self,zero_div]

private theorem stress_diff (M Q : ℝ) (hx : Ingoing.regular a x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) (i j : Idx) :
    DifferentiableAt ℝ (fun y => mixed (density M a Q F y) (F y) i j) x := by
  have hd := density_diff M Q hx hf
  unfold mixed
  apply DifferentiableAt.sub
  · exact DifferentiableAt.fun_sum fun k _ => (hd i k).mul (hf j k)
  split_ifs
  · simp only [div_eq_inv_mul]
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ =>
      (hd i k).mul (hf i k)
  exact differentiableAt_const _

/-- The averaged current is differentiable wherever the Maxwell
equations and phase laws hold in the chart. -/
theorem Helical.current_diff (p : Helical M a Q ω m F G x) (hx : Ingoing.regular a x)
    (i j : Idx) : DifferentiableAt ℝ (fun y => current M a Q F G y i j) x :=
  (stress_diff M Q hx p.1.diff i j).add (stress_diff M Q hx p.2.diff i j)

/-- Opposite phase derivatives of the two quadratures cancel in
each component of the averaged stress. -/
theorem Helical.current_phase (p : Helical M a Q ω m F G x) (hx : Ingoing.regular a x)
    {b : Idx} (hr : b ≠ R₁) (hu : b ≠ U₂) {c d : ℝ} (he : c + d = 0)
    (df : ∀ i k, ∂_ b (fun y => F y i k) x = c*G x i k)
    (dg : ∀ i k, ∂_ b (fun y => G y i k) x = d*F x i k)
    (i j : Idx) : ∂_ b (fun y => current M a Q F G y i j) x = 0 := by
  let P (i j k : Idx) (y : SpaceTime 3) :=
    density M a Q F y i k * F y j k + density M a Q G y i k * G y j k
  let T (i j : Idx) (y : SpaceTime 3) := ∑ k, P i j k y
  let D (y : SpaceTime 3) := ∑ i, T i i y
  have af := density_diff M Q hx p.1.diff
  have ag := density_diff M Q hx p.2.diff
  have dp (i j k : Idx) : DifferentiableAt ℝ (P i j k) x :=
    ((af i k).mul (p.1.diff j k)).add ((ag i k).mul (p.2.diff j k))
  have dt (i j : Idx) : DifferentiableAt ℝ (T i j) x :=
    DifferentiableAt.fun_sum fun k _ => dp i j k
  have dd : DifferentiableAt ℝ D x := DifferentiableAt.fun_sum fun i _ => dt i i
  have zp (i j k : Idx) : ∂_ b (P i j k) x = 0 := by
    unfold P
    rw [deriv_add_at (f := fun y => density M a Q F y i k * F y j k)
      (g := fun y => density M a Q G y i k * G y j k) b
      ((af i k).mul (p.1.diff j k)) ((ag i k).mul (p.2.diff j k)),
      deriv_mul_at b (af i k) (p.1.diff j k), deriv_mul_at b (ag i k) (p.2.diff j k),
      density_phase M Q hx p.1.diff hr hu df, density_phase M Q hx p.2.diff hr hu dg,df,dg]
    linear_combination (density M a Q G x i k * F x j k + density M a Q F x i k * G x j k) * he
  have zt (i j : Idx) : ∂_ b (T i j) x = 0 := by
    change ∂_ b (fun y => ∑ k, P i j k y) x = 0
    rw [deriv_sum_at b (P i j) (dp i j)]
    simp [zp]
  have zd : ∂_ b D x = 0 := by
    unfold D
    rw [deriv_sum_at b (fun i => T i i) (fun i => dt i i)]
    simp [zt]
  have eq : (fun y => current M a Q F G y i j) =
      (fun y => T i j y - if i = j then (4 : ℝ)⁻¹ * D y else 0) := by
    funext y
    split_ifs with h <;> simp [current,mixed,T,P,D,h,Finset.sum_add_distrib]
    ring
  rw [eq]
  by_cases h : i = j
  · simp only [h,ite_true,deriv_sub_at b (dt j j) (dd.const_mul _),
      deriv_const_mul_at b _ dd, zd,zt,mul_zero,sub_zero]
  · simpa only [h,ite_false,sub_zero] using zt i j

/-- Local two-dimensional conservation law for a helical Maxwell
mode, derived from the full four-dimensional stress divergence. -/
theorem Helical.transport (p : Helical M a Q ω m F G x) (hx : Ingoing.regular a x) :
    ∂_ R₁ (fun y => current M a Q F G y R₁ V₀) x +
      ∂_ U₂ (fun y => current M a Q F G y U₂ V₀) x = 0 := by
  have d : divergence (current M a Q F G) x V₀ = 0 := by
    have e (i : Idx) := deriv_add_at i (stress_diff M Q hx p.1.diff i V₀)
      (stress_diff M Q hx p.2.diff i V₀)
    unfold divergence current
    simp only [e,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (p.1.conserved hx) (p.2.conserved hx)).trans (zero_add _)
  rw [divergence,sum4,
    p.current_phase hx (by decide) (by decide) (by ring) p.1.time p.2.time,
    p.current_phase hx (by decide) (by decide) (by ring) p.1.azimuth p.2.azimuth,
    zero_add,add_zero] at d
  exact d


end PhyslibElectromagnetism.Curved.Superradiance
