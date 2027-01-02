# Varying the observation point and the retarded endpoint

Module `PhyslibElectromagnetism.Curved.NullVariation`, source [`PhyslibElectromagnetism/Curved/NullVariation.lean`](../../../PhyslibElectromagnetism/Curved/NullVariation.lean).

For a moving source the last contributing event changes with the
observer. We separate its derivative from the integral of the interior
field. A shrinking interval is rescaled to [0,1], so its contribution
only uses continuity of the kernel at the endpoint.

### `PhyslibElectromagnetism.Curved.NullGreen.endpoint`

A moving endpoint contributes its speed times the integrand.
No derivative of the integrand is needed for this boundary term.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.endpoint {x b y : ℝ} {F : ℝ × ℝ → ℝ} {p q : ℝ → ℝ}
  (hf : Continuous F) (hp : ContinuousAt p x) (hq : HasDerivAt q y x) (he : q x = b) :
  HasDerivAt (fun z => ∫ (s : ℝ) in b..q z, F (p z, s)) (y * F (p x, b)) x
```

Hypotheses:

- `hf : Continuous F`
- `hp : ContinuousAt p x`
- `hq : HasDerivAt q y x`
- `he : q x = b`

### `PhyslibElectromagnetism.Curved.NullGreen.along`

The Riemann function along any differentiable observation path
at fixed source a. The derivatives are given by null-edge integrals.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.along {V : ℝ → ℝ} {C x : ℝ} (hv : Continuous V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a : ℝ) {p q : ℝ → ℝ} {d e : ℝ}
  (hp : HasDerivAt p d x) (hq : HasDerivAt q e x) :
  HasDerivAt (fun z => PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, p z, q z))
    (d * PhyslibElectromagnetism.Curved.NullGreen.du V (a, p x, q x) +
      e * PhyslibElectromagnetism.Curved.NullGreen.dv V (a, p x, q x))
    x
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hp : HasDerivAt p d x`
- `hq : HasDerivAt q e x`

### `PhyslibElectromagnetism.Curved.NullGreen.leibniz`

Leibniz rule on a finite source interval, retaining its endpoint
contribution even when the incoming and outgoing null cuts differ.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.leibniz {x b y : ℝ} {F G : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
  (hf : Continuous F) (hg : Continuous G)
  (hd : ∀ (r s : ℝ), HasDerivAt (fun z => F (z, s)) (G (r, s)) r) (a : ℝ) (hq : HasDerivAt q y x)
  (he : q x = b) :
  HasDerivAt (fun z => ∫ (s : ℝ) in a..q z, F (z, s)) ((∫ (s : ℝ) in a..b, G (x, s)) + y * F (x, b))
    x
```

Hypotheses:

- `hf : Continuous F`
- `hg : Continuous G`
- `hd : ∀ (r s : ℝ), HasDerivAt (fun z => F (z, s)) (G (r, s)) r`
- `hq : HasDerivAt q y x`
- `he : q x = b`
