/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.RotatingStress
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Kerr–Newman connection in the cosine chart

The GRKit curvature check uses rational functions of r and u = cos θ.
Here the chart and its Levi-Civita connection are Physlib's. To differentiate
the nonconstant coefficients twice, we store a first derivative with a proof
for each scalar expression on the regular chart. We first differentiate the
metric to verify a sparse table of connection coefficients. The same rules
then differentiate that table in the Ricci contraction. No derivative tables
or values of the curvature are assumed.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Rotating

open SpaceTime GeneralRelativity
open scoped SpaceTime Topology

local notation "T₀" => (Sum.inl 0 : Idx)
local notation "R₁" => (Sum.inr 0 : Idx)
local notation "U₂" => (Sum.inr 1 : Idx)
local notation "P₃" => (Sum.inr 2 : Idx)

variable {M a Q : ℝ} {x : SpaceTime 3}

/-- A scalar field with its certified first partial derivatives on the
regular chart, in the order t,r,u,φ. -/
structure Jet (M a Q : ℝ) where
  val : SpaceTime 3 → ℝ
  slope : Idx → SpaceTime 3 → ℝ
  diff : ∀ {x}, regular M a Q x → DifferentiableAt ℝ val x
  correct : ∀ {x}, regular M a Q x → ∀ i, ∂_ i val x = slope i x

namespace Jet

/-- Constant scalar on the chart. -/
def C (c : ℝ) : Jet M a Q :=
  ⟨fun _ => c, fun _ _ => 0, fun _ => differentiableAt_const _, fun _ i => deriv_const_at i c _⟩

/-- The coordinate function with its Kronecker derivative. -/
def coord (j : Idx) : Jet M a Q :=
  ⟨fun z => z j, fun i _ => if i = j then 1 else 0,
    fun _ => differentiableAt_coord j _, fun _ i => deriv_apply_self j i _⟩

/-- The zero field and its four vanishing derivatives. -/
instance : Zero (Jet M a Q) := ⟨C 0⟩

/-- Pointwise addition with the chart derivative of a sum. -/
instance : Add (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z + g.val z, fun i z => f.slope i z + g.slope i z,
    fun hx => (f.diff hx).add (g.diff hx), fun hx i => by
      rw [deriv_add_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Pointwise subtraction with the chart derivative of a difference. -/
instance : Sub (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z - g.val z, fun i z => f.slope i z - g.slope i z,
    fun hx => (f.diff hx).sub (g.diff hx), fun hx i => by
      rw [deriv_sub_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Pointwise multiplication with the chart product rule. -/
instance : Mul (Jet M a Q) := ⟨fun f g =>
  ⟨fun z => f.val z * g.val z, fun i z => f.slope i z * g.val z + f.val z * g.slope i z,
    fun hx => (f.diff hx).mul (g.diff hx), fun hx i => by
      rw [deriv_mul_at i (f.diff hx) (g.diff hx), f.correct hx, g.correct hx]⟩⟩

/-- Negation of both the field and its first derivatives. -/
instance : Neg (Jet M a Q) := ⟨fun f =>
  ⟨fun z => -f.val z, fun i z => -f.slope i z,
    fun hx => (f.diff hx).neg, fun hx i => by rw [deriv_neg_at, f.correct hx]⟩⟩

/-- Reciprocal only needs a nonvanishing denominator on the regular set. -/
def recip (f : Jet M a Q) (h : ∀ {z}, regular M a Q z → f.val z ≠ 0) : Jet M a Q :=
  ⟨fun z => (f.val z)⁻¹, fun i z => -f.slope i z * (f.val z)⁻¹ * (f.val z)⁻¹,
    fun hx => (f.diff hx).inv (h hx), fun hx i => by
      rw [deriv_inv_at i (f.diff hx) (h hx), f.correct hx]⟩

variable (f g : Jet M a Q) (i : Idx) (z : SpaceTime 3)
@[simp] private theorem zero_v : (0 : Jet M a Q).val z = 0 := rfl
@[simp] private theorem zero_d : (0 : Jet M a Q).slope i z = 0 := rfl
@[simp] private theorem add_v : (f+g).val z = f.val z + g.val z := rfl
@[simp] private theorem add_d : (f+g).slope i z = f.slope i z + g.slope i z := rfl
@[simp] private theorem sub_v : (f-g).val z = f.val z - g.val z := rfl
@[simp] private theorem sub_d : (f-g).slope i z = f.slope i z - g.slope i z := rfl
@[simp] private theorem mul_v : (f*g).val z = f.val z * g.val z := rfl
@[simp] private theorem mul_d : (f*g).slope i z = f.slope i z * g.val z + f.val z * g.slope i z := rfl
@[simp] private theorem neg_v : (-f).val z = -f.val z := rfl
@[simp] private theorem neg_d : (-f).slope i z = -f.slope i z := rfl

/-- Square of the radius plus the squared rotation parameter. -/
def B : Jet M a Q := coord R₁ * coord R₁ + C (a^2)

/-- Squared sine in the cosine chart. -/
def Y : Jet M a Q := C 1 - coord U₂ * coord U₂

/-- The volume factor Σ. -/
def S : Jet M a Q := coord R₁ * coord R₁ + C (a^2) * (coord U₂ * coord U₂)

/-- The horizon polynomial Δ. -/
def D : Jet M a Q := B - C (2*M) * coord R₁ + C (Q^2)

/-- Inverse of Σ. -/
def s : Jet M a Q := recip S fun hx => by simpa [S, C, coord, ← pow_two, weight, sigma] using hx.1
/-- Inverse of Δ. -/
def d : Jet M a Q := recip D fun hx => by simpa [D, B, C, coord, ← pow_two, delta] using hx.2.1
/-- Inverse of 1−u². -/
def y : Jet M a Q := recip Y fun hx => by simpa [Y, C, coord, ← pow_two] using hx.2.2

@[simp] private theorem Sv : (S : Jet M a Q).val z = weight a z := by
  simp [S, C, coord, weight, sigma, pow_two]
@[simp] private theorem Dv : (D : Jet M a Q).val z = delta M a Q (z R₁) := by
  simp [D, B, C, coord, delta, pow_two]
@[simp] private theorem Yv : (Y : Jet M a Q).val z = 1 - z U₂ ^ 2 := by
  simp [Y, C, coord, pow_two]
@[simp] private theorem Bv : (B : Jet M a Q).val z = z R₁ ^ 2 + a^2 := by
  simp [B, C, coord, pow_two]

@[simp] private theorem sd : (s : Jet M a Q).slope i z =
    -(S : Jet M a Q).slope i z * (weight a z)⁻¹ * (weight a z)⁻¹ := by simp [s, recip]
@[simp] private theorem dd : (d : Jet M a Q).slope i z =
    -(D : Jet M a Q).slope i z * (delta M a Q (z R₁))⁻¹ * (delta M a Q (z R₁))⁻¹ := by simp [d, recip]
@[simp] private theorem yd : (y : Jet M a Q).slope i z =
    -(Y : Jet M a Q).slope i z * (1 - z U₂ ^ 2)⁻¹ * (1 - z U₂ ^ 2)⁻¹ := by simp [y, recip]

@[simp] private theorem sv : (s : Jet M a Q).val z = (weight a z)⁻¹ := by simp [s, recip]
@[simp] private theorem dv : (d : Jet M a Q).val z = (delta M a Q (z R₁))⁻¹ := by simp [d, recip]
@[simp] private theorem yv : (y : Jet M a Q).val z = (1 - z U₂ ^ 2)⁻¹ := by simp [y, recip]

@[simp] private theorem Bd : (B : Jet M a Q).slope i z =
    (if i = R₁ then 2 * z R₁ else 0) := by
  by_cases h : i = R₁ <;> simp [B, C, coord, h, two_mul]
@[simp] private theorem Dd : (D : Jet M a Q).slope i z =
    (if i = R₁ then 2 * (z R₁ - M) else 0) := by
  by_cases h : i = R₁ <;> simp [D, C, coord, h, mul_sub]
@[simp] private theorem Yd : (Y : Jet M a Q).slope i z =
    (if i = U₂ then -(2 * z U₂) else 0) := by
  by_cases h : i = U₂ <;> simp [Y, C, coord, h, two_mul]
@[simp] private theorem Sd : (S : Jet M a Q).slope i z =
    (if i = R₁ then 2 * z R₁ else if i = U₂ then 2 * a^2 * z U₂ else 0) := by
  fin_cases i <;> simp [S, C, coord] <;> ring

end Jet

open Jet

private def gJet (M a Q : ℝ) (i j : Idx) : Jet M a Q :=
  let tφ : Jet M a Q := C (-a) * Y * (B-D) * s
  if i = T₀ then if j = T₀ then (C (a^2)*Y-D)*s else if j = P₃ then tφ else 0
  else if i = P₃ then if j = T₀ then tφ
    else if j = P₃ then Y*(B*B-C (a^2)*D*Y)*s else 0
  else if i = R₁ ∧ j = R₁ then S*d else if i = U₂ ∧ j = U₂ then S*y else 0

private theorem gJet_eq (M a Q : ℝ) (i j : Idx) :
    (gJet M a Q i j).val = fun z => metric M a Q z i j := by
  funext z
  fin_cases i <;> fin_cases j <;> simp [gJet, metric, block, C, div_eq_mul_inv, ← pow_two]

/-- Sparse table of connection coefficients, grouped by the upper index.
The two Killing directions couple only to a radial or polar index. -/
def connection (M a Q : ℝ) (k i j : Idx) : Jet M a Q :=
  let r : Jet M a Q := coord R₁
  let u : Jet M a Q := coord U₂
  let w : Jet M a Q := B - D
  let H : Jet M a Q := r*w - C M*S
  let V : Jet M a Q := C (a^2)*u*w*s*s
  if k = T₀ ∨ k = P₃ then
    if (i = R₁ ∧ j = T₀) ∨ (j = R₁ ∧ i = T₀) then
      (if k = T₀ then B else C a)*H*s*s*d
    else if (i = U₂ ∧ j = T₀) ∨ (j = U₂ ∧ i = T₀) then
      if k = T₀ then V else C a*u*w*s*s*y
    else if (i = R₁ ∧ j = P₃) ∨ (j = R₁ ∧ i = P₃) then
      if k = T₀ then C (-a)*Y*(B*H + r*w*S)*s*s*d
      else (r*S*(D - C (a^2)*Y)-C (a^2)*Y*H)*s*s*d
    else if (i = U₂ ∧ j = P₃) ∨ (j = U₂ ∧ i = P₃) then
      if k = T₀ then C (-a)*Y*V else -u*y - V
    else 0
  else if i = T₀ ∧ j = T₀ then
    if k = R₁ then D*H*s*s*s else Y*V*s
  else if (i = T₀ ∧ j = P₃) ∨ (j = T₀ ∧ i = P₃) then
    if k = R₁ then C (-a)*Y*D*H*s*s*s else C (-a)*Y*u*w*B*s*s*s
  else if i = P₃ ∧ j = P₃ then
    if k = R₁ then Y*D*(C (a^2)*Y*H-r*S*S)*s*s*s
    else Y*u*(B*B*B-C (a^2)*Y*D*(B+S))*s*s*s
  else if i = R₁ ∧ j = R₁ then
    if k = R₁ then r*s - (r-C M)*d else C (-(a^2))*u*Y*s*d
  else if i = U₂ ∧ j = U₂ then
    if k = R₁ then -D*r*s*y else C (a^2)*u*s + u*y
  else if (i = R₁ ∧ j = U₂) ∨ (j = R₁ ∧ i = U₂) then
    if k = R₁ then C (a^2)*u*s else r*s
  else 0

private theorem sum4 (f : Idx → ℝ) : ∑ i, f i = f T₀ + (f R₁ + f U₂ + f P₃) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

private theorem b_eq (a : ℝ) (x : SpaceTime 3) :
    x R₁ ^ 2 + a^2 = weight a x + a^2 * (1 - x U₂ ^ 2) := by
  unfold weight sigma
  ring

set_option maxHeartbeats 7000000 in
private theorem gamma_values (hx : regular M a Q x) (k i j : Idx) :
    (1 / 2 : ℝ) * (∑ l, inverse M a Q x k l *
      ((gJet M a Q j l).slope i x + (gJet M a Q i l).slope j x -
        (gJet M a Q i j).slope l x)) = (connection M a Q k i j).val x := by
  obtain ⟨hS, hD, hY⟩ := hx
  rw [sum4]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [inverse, block, gJet, connection, C, Jet.coord, b_eq] <;>
    field_simp <;> ring

/-- The Kerr–Newman metric as a Physlib coordinate metric. Its domain
excludes the polar axes, ring singularity and coordinate horizons. -/
def chart (M a Q : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (metric M a Q) (inverse M a Q) {z | regular M a Q z}
    (metric_symm M a Q) (fun _ hz => inverse_metric hz)

/-- The covariant components of the Physlib chart reproduce the rotating metric. -/
@[simp] theorem chart_g (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    (chart M a Q).gComp x i j = metric M a Q x i j := by simp [chart]

/-- The contravariant components of the Physlib chart reproduce the supplied inverse. -/
@[simp] theorem chart_gi (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) :
    (chart M a Q).ginvComp x i j = inverse M a Q x i j := by simp [chart]

/-- All 64 entries of the connection table follow from the metric. -/
theorem christoffel (hx : regular M a Q x) (k i j : Idx) :
    (chart M a Q).christoffel x k i j = (connection M a Q k i j).val x := by
  have dg (i j k : Idx) :
      ∂_ i (fun z => metric M a Q z j k) x = (gJet M a Q j k).slope i x := by
    rw [← gJet_eq, Jet.correct _ hx]
  simp only [CoordinateMetric.christoffel, chart_g, chart_gi, dg]
  exact gamma_values hx k i j

/-- Each regular point has a neighbourhood where all three denominators
remain nonzero. -/
theorem regular_nhds (hx : regular M a Q x) : ∀ᶠ z in 𝓝 x, regular M a Q z := by
  have sh := (Jet.S : Jet M a Q).diff hx
  have dh := (Jet.D : Jet M a Q).diff hx
  have yh := (Jet.Y : Jet M a Q).diff hx
  have hs := sh.continuousAt.eventually_ne (by simpa using hx.1 : (Jet.S : Jet M a Q).val x ≠ 0)
  have hd := dh.continuousAt.eventually_ne (by simpa using hx.2.1 : (Jet.D : Jet M a Q).val x ≠ 0)
  have hy := yh.continuousAt.eventually_ne (by simpa using hx.2.2 : (Jet.Y : Jet M a Q).val x ≠ 0)
  filter_upwards [hs, hd, hy] with z hz dz yz
  exact ⟨by simpa using hz, by simpa using dz, by simpa using yz⟩

private theorem derivative_gamma (hx : regular M a Q x) (l k i j : Idx) :
    ∂_ l (fun z => (chart M a Q).christoffel z k i j) x =
      (connection M a Q k i j).slope l x := by
  exact (deriv_congr_nhds l ((regular_nhds hx).mono fun z hz =>
    christoffel hz k i j)).trans ((connection M a Q k i j).correct hx l)

private def contraction (M a Q : ℝ) (x : SpaceTime 3) (i j : Idx) : ℝ :=
  let G := connection M a Q
  ∑ k, ((G k j i).slope k x - (G k k i).slope j x +
    ∑ l, ((G k k l).val x * (G l j i).val x - (G k j l).val x * (G l k i).val x))

private theorem charge (M a Q : ℝ) (x : SpaceTime 3) :
    Q^2 = delta M a Q (x R₁) - (x R₁ ^ 2 + a^2) + 2*M*x R₁ := by
  unfold delta
  ring

-- Each component is a rational identity. Eliminate Q² in favour of Δ
-- to keep the horizon factors intact until denominators have cancelled.
set_option maxHeartbeats 16000000 in
private theorem contract_eq (hx : regular M a Q x) (i j : Idx) :
    contraction M a Q x i j = ricciTarget M a Q x i j := by
  obtain ⟨hS, hD, hY⟩ := hx
  simp only [contraction, sum4]
  fin_cases i <;> fin_cases j <;> simp [connection, C, Jet.coord, ricciTarget, block]
  all_goals try rw [charge M a Q x]
  all_goals field_simp
  all_goals unfold weight sigma
  all_goals ring

/-- Ricci curvature computed from the metric in Physlib's Riemann convention.
The off-diagonal tφ component is retained. -/
theorem ricci (hx : regular M a Q x) (i j : Idx) :
    (chart M a Q).ricciComp x i j = ricciTarget M a Q x i j := by
  rw [← contract_eq hx i j]
  simp only [CoordinateMetric.ricciComp, CoordinateMetric.riemannComp, derivative_gamma hx,
    christoffel hx, contraction]

/-- The scalar curvature vanishes, including for nonzero charge and spin. -/
theorem scalar_zero (hx : regular M a Q x) : (chart M a Q).ricciScalar x = 0 := by
  simp only [CoordinateMetric.ricciScalar, chart_gi, ricci hx]
  exact ricciTarget_trace hx

/-- Every component of Einstein's equation, using the two-form obtained
by differentiating the potential and the curvature obtained by differentiating
the metric. The electromagnetic stress is the only source. -/
theorem einstein (hx : regular M a Q x) (i j : Idx) :
    (chart M a Q).einsteinComp x i j = 8 * Real.pi *
      stress (metric M a Q x) (inverse M a Q x) (field (potential a Q) x) i j := by
  rw [CoordinateMetric.einsteinComp, scalar_zero hx, mul_zero, zero_mul, sub_zero,
    ricci hx, stress_eq hx]

end PhyslibElectromagnetism.Curved.Rotating
