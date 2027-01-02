# Relative energy for the two nonlinear families

Module `PhyslibElectromagnetism.Curved.FastEnergy`, source [`PhyslibElectromagnetism/Curved/FastEnergy.lean`](../../../PhyslibElectromagnetism/Curved/FastEnergy.lean).

For any two classical solutions, including solutions with both families
varying, take the sum of squared differences of the Riemann invariants.
Its flux is causal and its production rate is bounded by the energy
times a constant depending on first spatial derivatives.

### `PhyslibElectromagnetism.Curved.Fast.tanh_lip`

The combined rapidity to velocity map is nonexpanding.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.tanh_lip : LipschitzWith 1 Real.tanh
```

### `PhyslibElectromagnetism.Curved.Fast.speed_lip`

The speed perturbation is bounded by the invariant perturbations.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.speed_lip (r s p q : ℝ) :
  |PhyslibElectromagnetism.Curved.Fast.speed r s - PhyslibElectromagnetism.Curved.Fast.speed p q| ≤
    |r - p| + |s - q|
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.energy`

Positive quadratic form in the invariant perturbations.

```lean
def PhyslibElectromagnetism.Curved.Fast.Classical.energy {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) :
  PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def energy : C1 I :=
  ((F.R.sub G.R).mul (F.R.sub G.R)).add ((F.S.sub G.S).mul (F.S.sub G.S))
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.flux`

Characteristic flux of the relative energy.

```lean
def PhyslibElectromagnetism.Curved.Fast.Classical.flux {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) :
  PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def flux : C1 I :=
  ((F.R.velocity F.S).mul ((F.R.sub G.R).mul (F.R.sub G.R))).add
    ((F.S.velocity F.R).mul ((F.S.sub G.S).mul (F.S.sub G.S)))
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.energy_eq`

Pointwise relative energy in terms of both invariant differences.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.energy_eq {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (t x : ℝ) :
  (F.energy G).val t x = (F.R.val t x - G.R.val t x) ^ 2 + (F.S.val t x - G.S.val t x) ^ 2
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.nonneg`

Relative energy is nonnegative.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.nonneg {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (t x : ℝ) : 0 ≤ (F.energy G).val t x
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.causal`

No energy influx at an inward-moving lightlike boundary.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.causal {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (t x : ℝ) :
  |(F.flux G).val t x| ≤ (F.energy G).val t x
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.Gradients`

A local bound on the first derivatives controlling energy growth.

```lean
def PhyslibElectromagnetism.Curved.Fast.Classical.Gradients {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (K t x : ℝ) : Prop
```

Definition:

```lean
def Gradients (K t x : ℝ) :=
  |(F.R.velocity F.S).dx t x| ≤ K ∧ |(F.S.velocity F.R).dx t x| ≤ K ∧
    |G.R.dx t x| ≤ K ∧ |G.S.dx t x| ≤ K
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.production`

Differential relative-energy estimate without freezing either family.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.production {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {t x K : ℝ}
  (F G : PhyslibElectromagnetism.Curved.Fast.Classical L I) (ht : t ∈ I)
  (hg : F.Gradients G K t x) :
  (F.energy G).dt t x + (F.flux G).dx t x ≤ 8 * K * (F.energy G).val t x
```

Hypotheses:

- `ht : t ∈ I`
- `hg : F.Gradients G K t x`
