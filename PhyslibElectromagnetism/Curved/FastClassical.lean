/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import PhyslibElectromagnetism.Curved.FastSimple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Classical data on a time strip

Package continuous first derivatives for energy estimates. The time
set specifies the slices of interest, with two-sided derivatives at
every point. For simple waves this regularity is inherited from the
initial invariant via the characteristic Jacobian.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Fast
open Set Filter Metric
open scoped NNReal Topology

open Real Shock

/-- Continuity on a time strip, including arbitrary spatial positions. -/
def OnStrip (I : Set ℝ) (f : Profile) :=
  ∀ t ∈ I, ∀ x, ContinuousAt (Function.uncurry f) (t,x)

/-- Scalar field with continuous first derivatives and the curve rule. -/
structure C1 (I : Set ℝ) where
  val : Profile
  dt : Profile
  dx : Profile
  cont : OnStrip I val
  time : OnStrip I dt
  space : OnStrip I dx
  jet : ∀ t ∈ I, ∀ x, Jet val t x (dt t x) (dx t x)

variable {I : Set ℝ} {L : Law} {t x : ℝ}

/-- Differential of one characteristic speed in invariant variables. -/
def rate (R S a b : ℝ) := (3 * a + b) / (4 * cosh ((3*R+S)/4)^2)

namespace C1

/-- Sum of two scalar fields. -/
def add (f g : C1 I) : C1 I where
  val t x := f.val t x + g.val t x
  dt t x := f.dt t x + g.dt t x
  dx t x := f.dx t x + g.dx t x
  cont t ht x := (f.cont t ht x).add (g.cont t ht x)
  time t ht x := (f.time t ht x).add (g.time t ht x)
  space t ht x := (f.space t ht x).add (g.space t ht x)
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_add (g.jet t ht x hu hv du dv) using 1
    ring

/-- Difference of two scalar fields. -/
def sub (f g : C1 I) : C1 I where
  val t x := f.val t x - g.val t x
  dt t x := f.dt t x - g.dt t x
  dx t x := f.dx t x - g.dx t x
  cont t ht x := (f.cont t ht x).sub (g.cont t ht x)
  time t ht x := (f.time t ht x).sub (g.time t ht x)
  space t ht x := (f.space t ht x).sub (g.space t ht x)
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_sub (g.jet t ht x hu hv du dv) using 1
    ring

/-- Product with continuous first derivatives. -/
def mul (f g : C1 I) : C1 I where
  val t x := f.val t x * g.val t x
  dt t x := f.dt t x * g.val t x + f.val t x * g.dt t x
  dx t x := f.dx t x * g.val t x + f.val t x * g.dx t x
  cont t ht x := (f.cont t ht x).mul (g.cont t ht x)
  time t ht x := ((f.time t ht x).mul (g.cont t ht x)).add
    ((f.cont t ht x).mul (g.time t ht x))
  space t ht x := ((f.space t ht x).mul (g.cont t ht x)).add
    ((f.cont t ht x).mul (g.space t ht x))
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_mul (g.jet t ht x hu hv du dv) using 1
    rw [hu, hv]
    ring

/-- The derivative rule for the speed preserves continuity. -/
theorem continuous_rate {p q a b : Profile} (hp : OnStrip I p) (hq : OnStrip I q)
    (ha : OnStrip I a) (hb : OnStrip I b) :
    OnStrip I (fun t x => rate (p t x) (q t x) (a t x) (b t x)) := by
  intro t ht x
  have hr := ((((hp t ht x).const_mul 3).add (hq t ht x)).div_const 4)
  have hc := (hasDerivAt_cosh _).continuousAt.comp hr
  exact (((ha t ht x).const_mul 3).add (hb t ht x)).div
    ((hc.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 (cosh_pos _).ne'))

/-- Characteristic speed as a differentiable scalar field. -/
def velocity (f g : C1 I) : C1 I where
  val t x := speed (f.val t x) (g.val t x)
  dt t x := rate (f.val t x) (g.val t x) (f.dt t x) (g.dt t x)
  dx t x := rate (f.val t x) (g.val t x) (f.dx t x) (g.dx t x)
  cont t ht x := (tanh_rate _).continuousAt.comp
    ((((f.cont t ht x).const_mul 3).add (g.cont t ht x)).div_const 4)
  time := continuous_rate f.cont g.cont f.time g.time
  space := continuous_rate f.cont g.cont f.space g.space
  jet t ht x := by
    intro u v s i j hu hv du dv
    have h := (((f.jet t ht x hu hv du dv).const_mul 3).fun_add
      (g.jet t ht x hu hv du dv)).div_const 4
    convert (tanh_rate _).comp s h using 1
    · rfl
    rw [hu, hv]
    unfold rate
    ring

end C1

/-- Classical transverse solution in Riemann variables, requiring the
physical current equations at each event. -/
structure Classical (L : Law) (I : Set ℝ) where
  R : C1 I
  S : C1 I
  ordered : ∀ t x, S.val t x < R.val t x
  physical : ∀ t ∈ I, ∀ x, Solves L (reconstruct R.val S.val ordered) t x

/-- Diagonal equations for any classical solution follow directly from
the physical currents, without a simple-wave hypothesis. -/
theorem Classical.system (F : Classical L I) (ht : t ∈ I) (x : ℝ) :
    F.R.dt t x + speed (F.R.val t x) (F.S.val t x) * F.R.dx t x = 0 ∧
    F.S.dt t x + speed (F.S.val t x) (F.R.val t x) * F.S.dx t x = 0 := by
  obtain ⟨⟨a,b,c,d,hy,hq⟩, h⟩ := F.physical t ht x
  have hh := (transport_iff L hy hq).mp h
  have hr' : Jet F.R.val t x (a+2*c) (b+2*d) := by
    intro u v s i j hu hv du dv
    simpa using Jet.right hy hq hu hv du dv
  have hs' : Jet F.S.val t x (a-2*c) (b-2*d) := by
    intro u v s i j hu hv du dv
    simpa using Jet.left hy hq hu hv du dv
  have hR : Jet F.R.val t x _ _ := F.R.jet t ht x
  have hS : Jet F.S.val t x _ _ := F.S.jet t ht x
  rw [hR.time.unique hr'.time, hR.space.unique hr'.space,
    hS.time.unique hs'.time, hS.space.unique hs'.space]
  simpa using hh

/-- For continuously differentiable initial data the simple wave is a
classical solution on any set of regular slices. -/
def Data.classical (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (reg : ∀ t ∈ I, ∃ δ, Regular D.V t δ) : Classical L I := by
  have hw : OnStrip I D.wave := by
    intro t ht x
    obtain ⟨_, hr⟩ := reg t ht
    exact (D.diff _).continuousAt.comp (D.causal.cont hr x)
  have hv : ContDiff ℝ 1 D.V := by
    have he : D.V = fun r => sinh ((3 * D.R r + D.S)/4) / cosh ((3 * D.R r + D.S)/4) := by
      funext r
      exact tanh_eq_sinh_div_cosh _
    rw [he]
    have hh := ((((contDiff_const (c := (3:ℝ))).mul h).add (contDiff_const (c := D.S))).div_const 4)
    exact hh.sinh.div hh.cosh (fun _ => (cosh_pos _).ne')
  have hd : OnStrip I D.slope := by
    intro t ht x
    obtain ⟨_, hr⟩ := reg t ht
    have hf := D.causal.cont hr x
    exact ((h.continuous_deriv (by decide)).continuousAt.comp hf).div
      (continuousAt_const.add (continuousAt_fst.mul
        ((hv.continuous_deriv (by decide)).continuousAt.comp hf)))
      (hr.1.trans_le (hr.2 (foot D.V t x))).ne'
  let R : C1 I := ⟨D.wave, fun t x => -speed (D.wave t x) D.S * D.slope t x, D.slope, hw,
    fun t ht x => by
      obtain ⟨_, hr⟩ := reg t ht
      exact ((D.causal.diff _).continuousAt.comp (D.causal.cont hr x)).neg.mul (hd t ht x),
    hd, fun t ht x => (reg t ht).elim fun _ hr => D.wave_jet hr x⟩
  let S : C1 I := ⟨fun _ _ => D.S, fun _ _ => 0, fun _ _ => 0,
    fun _ _ _ => continuousAt_const, fun _ _ _ => continuousAt_const,
    fun _ _ _ => continuousAt_const, by
      intro t ht x u v s i j hu hv du dv
      simpa using hasDerivAt_const s D.S⟩
  refine ⟨R, S, D.order, fun t ht x => ?_⟩
  obtain ⟨_, hr⟩ := reg t ht
  exact D.solves L hr x


end PhyslibElectromagnetism.Curved.Fast
