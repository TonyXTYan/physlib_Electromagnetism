/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Optics.Fresnel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A matched negative-index slab

Use exp(+iωt − ik·r) and real, isotropic relative permittivity and permeability
both −1 at a single frequency. The two surrounding half-spaces are vacuum.
The transverse component u and longitudinal components p (vacuum) and q (slab)
are in units of the vacuum wave number. For scalar TE Eᵧ or TM Hᵧ the normal
power is proportional to p in vacuum and q/(−1) in the slab. The tangential
power is proportional to u and −u, respectively. These plane-wave relations
and the scalar dispersion laws are inputs. The Fresnel algebra applies to the
continuous pair of tangential components with the same positive normalisation.

This is a frequency-domain idealisation. No bandwidth, material realisation,
evanescent excitation or causal build-up of a field is inferred.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Slab

/-- For a propagating mode and positive outgoing normal power, the signed
longitudinal wave number must reverse. The normalised admittances match and
a unit incident scalar amplitude from vacuum has no reflected wave. -/
theorem matched_branch (u p q : ℝ) (hp : 0 < p) (hq : 0 < q / (-1))
    (vacuum : u^2 + p^2 = 1) (medium : u^2 + q^2 = 1) :
    q = -p ∧ q / (-1) = p ∧
    Fresnel.outgoing p (q / (-1)) 1 0 = 0 ∧ Fresnel.outgoing (q / (-1)) p 0 1 = 1 := by
  rw [div_neg, div_one] at hq
  have reverse : q = -p := by
    have h : (p - q) * (p + q) = 0 := by nlinarith
    have hne : p - q ≠ 0 := by linarith
    linarith [(mul_eq_zero.mp h).resolve_left hne]
  have hy : q / (-1) = p := by rw [div_neg, div_one, reverse, neg_neg]
  refine ⟨reverse, hy, ?_⟩
  rw [hy]
  have h := (Fresnel.one_sided p p).2
  rw [(Fresnel.one_sided p p).1, h, sub_self, zero_div, two_mul, div_self (add_pos hp hp).ne']
  exact ⟨rfl, rfl⟩

/-- A source at z = 0 is a distance a before the slab of thickness d,
with 0 < a < d. In common length units an energy ray of slope m in vacuum
and −m in the slab crosses the source axis at z = 2a inside and z = 2d
outside. The inequalities place each crossing in its physical region. -/
theorem ray_images (m a d : ℝ) (ha : 0 < a) (had : a < d) :
    a < 2*a ∧ 2*a < a+d ∧ a+d < 2*d ∧
    m*a + (-m)*(2*a-a) = 0 ∧ m*a + (-m)*d + m*(2*d-(a+d)) = 0 := by
  exact ⟨by linarith, by linarith, by linarith, by ring, by ring⟩

/-- A spectral component with vacuum propagation exponent w per unit length
and opposite exponent in the slab recovers its original amplitude and phase
at the second image plane. This also holds algebraically for real w if the
growing solution has already been selected. Interface matching is separate. -/
theorem phase_recovery (w U : ℂ) (a d : ℝ) :
    U * Complex.exp (w * a) * Complex.exp (-w * d) * Complex.exp (w * (d - a)) = U := by
  rw [mul_assoc U, mul_assoc U, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf
  simp

end PhyslibElectromagnetism.Slab
