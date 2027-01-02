/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibElectromagnetism.Curved.PolarSpace

/-!
# Complete associated Legendre basis in L²(dx)

To show totality multiply a possible orthogonal remainder by the
polar weight. Polynomial approximation annihilates the result against
all continuous tests. The only possible zeros of the multiplier are
the measure-zero poles. No endpoint regularity of the L² input is
required.
-/

@[expose] public section
noncomputable section
namespace PhyslibElectromagnetism.Curved.Angular
open Real Set Filter Topology

open MeasureTheory
open scoped ComplexConjugate

private def weight (k : ℕ) : C(Latitude, ℂ) :=
  ⟨fun x => ((-Real.sqrt (1-x.val^2))^k : ℝ),
    Complex.continuous_ofReal.comp
      (((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt.neg).pow k)⟩

private def includeReal : C(Latitude, ℝ) →L[ℝ] C(Latitude, ℂ) :=
  Complex.ofRealCLM.compLeftContinuous ℝ Latitude

private def embed : C(Latitude, ℂ) →L[ℂ] Polar :=
  ContinuousMap.toLp 2 latMeasure ℂ

private theorem tests {k : ℕ} {g : Polar}
    (h : ∀ n, inner ℂ g (embed (includeReal (poly (k+n) k))) = 0) : g = 0 := by
  let T := ((innerSL ℂ g).comp embed).restrictScalars ℝ
  have realTest (f : C(Latitude, ℝ)) : inner ℂ g (embed (includeReal f)) = 0 :=
    total (T.comp includeReal) (k := k) h f
  have allTest (f : C(Latitude, ℂ)) : inner ℂ g (embed f) = 0 := by
    let u : C(Latitude, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
    let v : C(Latitude, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
    have e : f = includeReal u + Complex.I • includeReal v := by
      ext1 x
      change f x = ((f x).re : ℂ) + Complex.I * (f x).im
      rw [mul_comm, Complex.re_add_im]
    rw [e, map_add, map_smul, inner_add_right, inner_smul_right, realTest, realTest, mul_zero,
      add_zero]
  have hd : DenseRange embed := ContinuousMap.toLp_denseRange ℂ latMeasure ℂ (by norm_num)
  exact inner_self_eq_zero.mp (hd.induction_on (p := fun v => inner ℂ g v = 0) g
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) allTest)

/-- A polar datum orthogonal to all associated Legendre functions of
a fixed order is zero almost everywhere. -/
theorem raw_total (k : ℕ) (f : Polar) (h : ∀ n, inner ℂ f (raw k n) = 0) : f = 0 := by
  have hg : MemLp (fun x => weight k x * f x) 2 latMeasure :=
    ((weight k).memLp (p := ⊤) latMeasure ℂ).fun_mul (Lp.memLp f)
  let g : Polar := hg.toLp _
  have hgf : ⇑g =ᵐ[latMeasure] fun x => weight k x * f x := hg.coeFn_toLp
  have hz : g = 0 := by
    apply tests (k := k)
    intro n
    rw [← h n, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hh : ⇑(embed (includeReal (poly (k+n) k))) =ᵐ[latMeasure]
        fun x => (D (k+n) k x : ℂ) := ContinuousMap.coeFn_toLp latMeasure _
    filter_upwards [hgf,hh,raw_ae k n] with x he hu hv
    rw [RCLike.inner_apply', RCLike.inner_apply', he,hu,hv]
    simp [weight, polarMode]
    ring
  apply Lp.ext
  rw [hz] at hgf
  filter_upwards [hgf,weight_ae k,Lp.coeFn_zero ℂ 2 latMeasure] with x hx hw h0
  rw [h0] at hx ⊢
  apply (mul_eq_zero.mp hx.symm).resolve_left
  exact Complex.ofReal_ne_zero.mpr hw

/-- The orthogonal complement of the span of the polar modes is trivial. -/
theorem polar_complete (k : ℕ) :
    (Submodule.span ℂ (range (unitPolar k)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  apply raw_total k
  intro n
  have h := (Submodule.mem_orthogonal' _ _).mp hf (unitPolar k n)
    (Submodule.subset_span (mem_range_self n))
  rw [unitPolar,inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (raw_ne k n))))

/-- Hilbert basis at order k. Its nth vector has degree k+n. -/
def polarBasis (k : ℕ) : HilbertBasis ℕ ℂ Polar :=
  HilbertBasis.mkOfOrthogonalEqBot (unitPolar_orthonormal k) (polar_complete k)

/-- The Hilbert basis uses the explicit normalised associated
Legendre functions, with no arbitrary basis completion. -/
theorem polarBasis_apply (k n : ℕ) : polarBasis k n = unitPolar k n := by
  rw [polarBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Parseval's identity on the full polar interval. -/
theorem polar_parseval (k : ℕ) (f : Polar) :
    HasSum (fun n => ‖inner ℂ (unitPolar k n) f‖^2) (‖f‖^2) := by
  have h := lp.hasSum_norm (by norm_num) ((polarBasis k).repr f)
  simpa [HilbertBasis.repr_apply_apply, polarBasis_apply] using h

end PhyslibElectromagnetism.Curved.Angular
