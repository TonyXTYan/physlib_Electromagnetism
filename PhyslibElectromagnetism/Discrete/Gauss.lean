/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Abel

/-!
# Discrete Gauss constraint with sources

Take three commuting additive spatial differences on a common sample space.
For example, subtract each value from its neighbour on an infinite or periodic
Cartesian grid. Place components on compatible staggered sites. In SI include
the reciprocal pitch in each difference, so D is in C/m² and ρ in C/m³.
H and J below are time integrals over one step, in A s/m and C/m².
Use right-handed axes, ∂D/∂t = curl H − J, with J the free current.
No constitutive law is required. Boundary closures must separately justify
the commutation hypotheses. The result also applies to nonzero initial error.
-/

@[expose] public section

namespace PhyslibElectromagnetism.Discrete

variable {V : Type*} [AddCommGroup V] (x y z : V →+ V)

/-- Discrete divergence in the chosen orientation. -/
def divergence (f : V × V × V) : V := x f.1 + y f.2.1 + z f.2.2

/-- Discrete right-handed curl. -/
def curl (f : V × V × V) : V × V × V :=
  (y f.2.2 - z f.2.1, z f.1 - x f.2.2, x f.2.1 - y f.1)

variable (hxy : Function.Commute x y) (hyz : Function.Commute y z) (hzx : Function.Commute z x)

include hxy hyz hzx

/-- Pairwise commuting differences cancel every mixed term, without
interpolating any field onto the other field's sites. -/
theorem div_curl (f : V × V × V) :
    divergence x y z (curl x y z f) = 0 := by
  simp only [divergence, curl, map_sub, hxy f.2.2, hyz f.1, hzx f.2.1]
  abel

/-- Under the integrated Ampère update, the change of Gauss residual is the
negative continuity residual. Thus local charge conservation is necessary as
well as sufficient for preserving the constraint. -/
theorem gauss_iff_continuity (D H J : V × V × V) (ρ ρ' : V) :
    divergence x y z (D + curl x y z H - J) - ρ' = divergence x y z D - ρ ↔
    ρ' - ρ + divergence x y z J = 0 := by
  have step : divergence x y z (D + curl x y z H - J) =
      divergence x y z D + divergence x y z (curl x y z H) - divergence x y z J := by
    simp only [divergence, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, map_add, map_sub]
    abel
  rw [step, div_curl x y z hxy hyz hzx, add_zero, ← sub_eq_zero]
  have sign : divergence x y z D - divergence x y z J - ρ' - (divergence x y z D - ρ) =
      -(ρ' - ρ + divergence x y z J) := by abel
  rw [sign, neg_eq_zero]

end PhyslibElectromagnetism.Discrete
