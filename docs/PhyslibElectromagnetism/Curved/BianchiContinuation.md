# Global continuation of expanding homogeneous solutions

Module `PhyslibElectromagnetism.Curved.BianchiContinuation`, source [`PhyslibElectromagnetism/Curved/BianchiContinuation.lean`](../../../PhyslibElectromagnetism/Curved/BianchiContinuation.lean).

For each finite horizon the expansion estimate bounds the range of
every trajectory with the given initial state. The polynomial right
hand side has a uniform local existence time on this compact ball.
A finite induction passes the horizon, then uniqueness identifies the
resulting trajectories on overlaps.

### `PhyslibElectromagnetism.Curved.Bianchi.future`

One and the same classical solution covers every finite future time.
The interval extends a positive distance into the past of the initial
slice so that derivatives there are two-sided. This concerns comoving
proper time in the stated chart.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.future {γ : ℝ}
  {x : PhyslibElectromagnetism.Curved.Bianchi.State} (hγ : 1 ≤ γ)
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x)
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0)
  (he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta x) (t₀ : ℝ) :
  ∃ a < t₀, ∃ f, f t₀ = x ∧ ∀ T > t₀, PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a T
```

Hypotheses:

- `hγ : 1 ≤ γ`
- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x`
- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint x = 0`
- `he : 0 < PhyslibElectromagnetism.Curved.Bianchi.theta x`
