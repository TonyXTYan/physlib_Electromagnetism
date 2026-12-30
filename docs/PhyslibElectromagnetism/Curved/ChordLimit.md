# Convergence of Legendre reconstruction at the pole

Module `PhyslibElectromagnetism.Curved.ChordLimit`, source [`PhyslibElectromagnetism/Curved/ChordLimit.lean`](../../../PhyslibElectromagnetism/Curved/ChordLimit.lean).

For a C² profile in chordal distance s, integrate the partial
Dirichlet kernel by parts once. The residual is tested against a
pair of neighbouring Legendre polynomials. Off a small cap the
difference identity yields a bound proportional to 1/(ℓ+1).
The cap itself is controlled uniformly by its length in s.

### `PhyslibElectromagnetism.Curved.Chord.reconstruct`

At the north pole the natural degree-ordered Legendre sum of a
C² chordal profile converges to the value at s = 0. No convergence
of a formal series or extra condition on odd derivatives is required.

```lean
theorem PhyslibElectromagnetism.Curved.Chord.reconstruct {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
  Filter.Tendsto
    (fun l =>
      ∑ k ∈ Finset.range (l + 1), PhyslibElectromagnetism.Curved.Chord.mode (fun s => s * F s) k)
    Filter.atTop (nhds (F 0))
```

Hypotheses:

- `hF : ContDiff ℝ 2 F`
