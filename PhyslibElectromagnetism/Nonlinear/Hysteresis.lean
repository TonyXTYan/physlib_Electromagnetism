/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quasistatic relay energetics

Use a single material axis. Each independent Preisach relay contributes
±w in A/m. Its upper and lower switching fields are u and l in A/m,
with l < u. Write k = μ₀ w > 0 in tesla. Each switch occurs at the
first threshold crossing as the internal field varies continuously.
Work is the magnetic contribution ∫ μ₀ H dM per unit volume in J/m³.
Only the irreversible branch enters the relay results. An optional
smooth reversible term is treated separately.

A path here records signs after successive monotone field intervals.
Intervals without a switch may be included. The work uses the threshold
field at each transition and is independent of the rate of traversal.
-/

@[expose] public section

noncomputable section
namespace PhyslibElectromagnetism.Hysteresis

/-- A false state is a negative domain. At either threshold use the
state just after switching. Choose l < u for ordered thresholds. -/
def relay (l u H : ℝ) (old : Bool) : Bool :=
  if u ≤ H then true else if H ≤ l then false else old

/-- Return point memory. Starting below the inner reversal, returning
to a previous maximum restores the sign reached on the first visit.
This applies to each relay independently, including threshold equality. -/
theorem return_max (l u start low high : ℝ) (old : Bool)
    (hs : start ≤ low) (hl : low ≤ high) :
    let peak := relay l u high (relay l u start old)
    relay l u high (relay l u low peak) = peak := by
  dsimp only [relay]
  split_ifs <;> first | rfl | linarith

/-- The dual return point statement for a previous minimum. -/
theorem return_min (l u start low high : ℝ) (old : Bool)
    (hs : high ≤ start) (hl : low ≤ high) :
    let valley := relay l u low (relay l u start old)
    relay l u low (relay l u high valley) = valley := by
  dsimp only [relay]
  split_ifs <;> first | rfl | linarith

/-- Magnetic bias energy with a constant chosen to make the two
possible storage values nonnegative when k ≥ 0. -/
def stored (l u k : ℝ) (s : Bool) : ℝ :=
  k * (|(l+u)/2| + if s then (l+u)/2 else -(l+u)/2)

/-- Work of the field at a switch between two signs. -/
def work (l u k : ℝ) (before after : Bool) : ℝ :=
  if before = after then 0 else if after then 2*k*u else -2*k*l

/-- The exact work split gives heat k(u−l) per switch. -/
theorem work_split (l u k : ℝ) (before after : Bool) :
    work l u k before after =
      stored l u k after - stored l u k before + (if before = after then 0 else k*(u-l)) := by
  cases before <;> cases after <;> simp [work, stored] <;> ring

/-- Work on a full switching cycle equals four times coercivity times
the induction weight k. Bias cancels. -/
theorem cycle_work (l u k : ℝ) :
    work l u k false true + work l u k true false = 4*k*((u-l)/2) := by
  simp [work]
  ring

/-- Final sign after traversing the supplied sequence of signs. -/
def lastSign (s : Bool) : List Bool → Bool
  | [] => s
  | t :: rest => lastSign t rest

/-- Work accumulated by one relay over a finite sequence of signs. -/
def pathWork (l u k : ℝ) (s : Bool) : List Bool → ℝ
  | [] => 0
  | t :: rest => work l u k s t + pathWork l u k t rest

/-- With positive induction weight and ordered thresholds the work
dominates the storage change, even on an open path. -/
theorem passive (l u k : ℝ) (hlu : l < u) (hk : 0 < k)
    (s : Bool) (path : List Bool) :
    stored l u k (lastSign s path) - stored l u k s ≤ pathWork l u k s path := by
  induction path generalizing s with
  | nil => simp [lastSign, pathWork]
  | cons t rest ih =>
    have bound := ih t
    have loss : 0 ≤ k*(u-l) := (mul_pos hk (sub_pos.mpr hlu)).le
    rw [lastSign, pathWork, work_split]
    split <;> linarith

/-- A closed path of the relay cannot deliver net work to the source. -/
theorem closed_path (l u k : ℝ) (hlu : l < u) (hk : 0 < k)
    (s : Bool) (path : List Bool) (closed : lastSign s path = s) :
    0 ≤ pathWork l u k s path := by
  have h := passive l u k hlu hk s path
  rwa [closed, sub_self] at h

/-- With x = H/Hs, the reversible magnetisation Ms tanh x has storage
μ₀ Ms Hs times this dimensionless function. -/
def reversible (x : ℝ) := x * Real.tanh x - Real.log (Real.cosh x)

/-- The reversible branch satisfies dU = μ₀ H dM. In scaled variables
the storage derivative is x times the slope of tanh. -/
theorem reversible_rate (x : ℝ) :
    HasDerivAt reversible (x / Real.cosh x ^ 2) x := by
  open Real in
    have hn := (cosh_pos x).ne'
    have h : HasDerivAt tanh (1 / cosh x ^ 2) x := by
      have heq : tanh = fun t => sinh t / cosh t := funext tanh_eq_sinh_div_cosh
      rw [heq]
      refine ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) hn).congr_deriv ?_
      rw [← sq, ← sq, cosh_sq_sub_sinh_sq]
    refine (((hasDerivAt_id' x).mul h).sub ((hasDerivAt_cosh x).log hn)).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    ring

end PhyslibElectromagnetism.Hysteresis
