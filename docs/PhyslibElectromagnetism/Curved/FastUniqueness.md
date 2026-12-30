# Causal uniqueness and well-posedness for smooth transverse waves

Module `PhyslibElectromagnetism.Curved.FastUniqueness`, source [`PhyslibElectromagnetism/Curved/FastUniqueness.lean`](../../../PhyslibElectromagnetism/Curved/FastUniqueness.lean).

The cone inequality compares two classical solutions even when both
Riemann invariants vary. An initial interval determines the solution
inside its future domain of dependence. The characteristic construction
then gives a unique classical evolution for smooth simple-wave data.

### `PhyslibElectromagnetism.Curved.Fast.Classical.stability`

L² stability on the evolving domain of dependence for two classical
solutions, assuming bounds on the controlling spatial gradients.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.stability {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {T z r K : ℝ}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (ho : IsOpen I) (hi : Set.Icc 0 T ⊆ I)
  (hT : 0 ≤ T) (hr : T < r)
  (hg : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (z - r) (z + r), F.Gradients G K s x) :
  PhyslibElectromagnetism.Curved.Fast.localEnergy (F.energy G) z r T ≤
    Real.exp (8 * K * T) * PhyslibElectromagnetism.Curved.Fast.localEnergy (F.energy G) z r 0
```

Hypotheses:

- `ho : IsOpen I`
- `hi : Set.Icc 0 T ⊆ I`
- `hT : 0 ≤ T`
- `hr : T < r`
- `hg : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (z - r) (z + r), F.Gradients G K s x`

### `PhyslibElectromagnetism.Curved.Fast.Classical.bounded`

The gradient bound needed for the energy estimate always exists
on a compact rectangle inside the time strip.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.bounded {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {T : ℝ}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (hi : Set.Icc 0 T ⊆ I) (z r : ℝ) :
  ∃ K, ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (z - r) (z + r), F.Gradients G K s x
```

Hypotheses:

- `hi : Set.Icc 0 T ⊆ I`

### `PhyslibElectromagnetism.Curved.Fast.Classical.domain`

Equality of both invariants on the initial interval propagates to
the entire shrinking interval. No smallness is imposed on the data.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.domain {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {T z r : ℝ}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (ho : IsOpen I) (hi : Set.Icc 0 T ⊆ I)
  (hT : 0 ≤ T) (hr : T < r)
  (h : ∀ x ∈ Set.Icc (z - r) (z + r), F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x) (x : ℝ)
  (hx : x ∈ Set.Icc (z - (r - T)) (z + (r - T))) :
  F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x
```

Hypotheses:

- `ho : IsOpen I`
- `hi : Set.Icc 0 T ⊆ I`
- `hT : 0 ≤ T`
- `hr : T < r`
- `h : ∀ x ∈ Set.Icc (z - r) (z + r), F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x`
- `hx : x ∈ Set.Icc (z - (r - T)) (z + (r - T))`

### `PhyslibElectromagnetism.Curved.Fast.Classical.unique`

Uniqueness among all classical solutions on the strip, including
competitors with neither Riemann invariant assumed constant.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.unique {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {T : ℝ}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (ho : IsOpen I) (hi : Set.Icc 0 T ⊆ I)
  (hT : 0 ≤ T) (h : ∀ (x : ℝ), F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x) (x : ℝ) :
  F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x
```

Hypotheses:

- `ho : IsOpen I`
- `hi : Set.Icc 0 T ⊆ I`
- `hT : 0 ≤ T`
- `h : ∀ (x : ℝ), F.R.val 0 x = G.R.val 0 x ∧ F.S.val 0 x = G.S.val 0 x`

### `PhyslibElectromagnetism.Curved.Fast.Data.strip`

Common open time interval on each bounded set of slopes.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.strip (K : ℝ) : Set ℝ
```

Definition:

```lean
def strip (K : ℝ) := {s : ℝ | |s| * K < 1}
```

### `PhyslibElectromagnetism.Curved.Fast.Data.strip_open`

Continuous dependence of the lifespan on the slope bound is
expressed here by a strict open time condition.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.strip_open (K : ℝ) :
  IsOpen (PhyslibElectromagnetism.Curved.Fast.Data.strip K)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.evolve`

Existence in the full transverse system for C¹ simple-wave data
with bounded derivative.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.evolve {K : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ContDiff ℝ 1 D.R) (hb : ∀ (ξ : ℝ), |deriv D.R ξ| ≤ K) :
  PhyslibElectromagnetism.Curved.Fast.Classical L (PhyslibElectromagnetism.Curved.Fast.Data.strip K)
```

Definition:

```lean
def evolve (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (hb : ∀ ξ, |_root_.deriv D.R ξ| ≤ K) : Classical L (strip K) :=
  D.classical L h (fun _ hs => ⟨_, D.lifespan hb hs⟩)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.well_posed`

The nonlinear Cauchy problem has a solution and every classical
competitor agrees at all future times in the common strip.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.well_posed {K : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ContDiff ℝ 1 D.R) (hb : ∀ (ξ : ℝ), |deriv D.R ξ| ≤ K) :
  ∃ F,
    (∀ (x : ℝ), F.R.val 0 x = D.R x ∧ F.S.val 0 x = D.S) ∧
      ∀
        (G :
          PhyslibElectromagnetism.Curved.Fast.Classical L
            (PhyslibElectromagnetism.Curved.Fast.Data.strip K)),
        (∀ (x : ℝ), G.R.val 0 x = D.R x ∧ G.S.val 0 x = D.S) →
          ∀ T ∈ PhyslibElectromagnetism.Curved.Fast.Data.strip K,
            0 ≤ T → ∀ (x : ℝ), F.R.val T x = G.R.val T x ∧ F.S.val T x = G.S.val T x
```

Hypotheses:

- `h : ContDiff ℝ 1 D.R`
- `hb : ∀ (ξ : ℝ), |deriv D.R ξ| ≤ K`
