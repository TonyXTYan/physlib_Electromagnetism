# Global propagation across a compact radial interval

Module `PhyslibElectromagnetism.Curved.RadialFlow`, source [`PhyslibElectromagnetism/Curved/RadialFlow.lean`](../../../PhyslibElectromagnetism/Curved/RadialFlow.lean).

Mathlib's local Picard theorem applies on a fixed step independent of
the initial state for a uniformly Lipschitz homogeneous field. We join
finitely many such steps including the derivatives at the common ends.
The parameter describes a compactified exterior radius, with the horizon
at zero and spatial infinity at one.

### `PhyslibElectromagnetism.Curved.RadialFlow.exists_curve`

Existence across the whole compact interval, without a smallness
assumption on the Lipschitz bound or on the initial data.

```lean
theorem PhyslibElectromagnetism.Curved.RadialFlow.exists_curve.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {K : NNReal}
  (hl : ∀ (t : ℝ), LipschitzWith K (F t)) (hc : ∀ (x : E), Continuous fun t => F t x)
  (hz : ∀ (t : ℝ), F t 0 = 0) (x : E) : ∃ f, f 0 = x ∧ ∀ s ∈ Set.Icc 0 1, HasDerivAt f (F s (f s)) s
```

Hypotheses:

- `[CompleteSpace E]`
- `hl : ∀ (t : ℝ), LipschitzWith K (F t)`
- `hc : ∀ (x : E), Continuous fun t => F t x`
- `hz : ∀ (t : ℝ), F t 0 = 0`
