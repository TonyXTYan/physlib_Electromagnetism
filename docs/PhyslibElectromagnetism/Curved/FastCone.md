# Integrating energy inequalities on causal cones

Module `PhyslibElectromagnetism.Curved.FastCone`, source [`PhyslibElectromagnetism/Curved/FastCone.lean`](../../../PhyslibElectromagnetism/Curved/FastCone.lean).

Pull a shrinking interval back to −1 ≤ u ≤ 1. Space derivatives of
the transformed flux incorporate exactly the two moving boundary
terms and their signs follow from the causal flux bound. The spatial
integration requires no decay assumptions at infinity.

### `PhyslibElectromagnetism.Curved.Fast.OnStrip.slice`

Slice of a continuous field.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.OnStrip.slice {I : Set ℝ} {t : ℝ}
  {f : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : PhyslibElectromagnetism.Curved.Fast.OnStrip I f) (ht : t ∈ I) : Continuous (f t)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.OnStrip I f`
- `ht : t ∈ I`

### `PhyslibElectromagnetism.Curved.Fast.OnStrip.bound`

Uniform bound on any compact rectangle contained in the strip.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.OnStrip.bound {I : Set ℝ}
  {f : PhyslibElectromagnetism.Curved.Fast.Profile}
  (h : PhyslibElectromagnetism.Curved.Fast.OnStrip I f) {a b : ℝ} (hab : Set.Icc a b ⊆ I)
  (l r : ℝ) : ∃ K, ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc l r, |f t x| ≤ K
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Fast.OnStrip I f`
- `hab : Set.Icc a b ⊆ I`

### `PhyslibElectromagnetism.Curved.Fast.localEnergy`

Local energy on the shrinking interval of radius R − t about z.

```lean
def PhyslibElectromagnetism.Curved.Fast.localEnergy {I : Set ℝ}
  (E : PhyslibElectromagnetism.Curved.Fast.C1 I) (z R t : ℝ) : ℝ
```

Definition:

```lean
def localEnergy (E : C1 I) (z R t : ℝ) :=
  ∫ x in (z - (R-t))..(z + (R-t)), E.val t x
```

### `PhyslibElectromagnetism.Curved.Fast.cone`

Integrated causal energy estimate. The rate C is a pointwise
production bound on the compact rectangle, with no smallness assumption.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.cone {I : Set ℝ} {R T z C : ℝ}
  (E F : PhyslibElectromagnetism.Curved.Fast.C1 I) (ho : IsOpen I) (hi : Set.Icc 0 T ⊆ I)
  (hT : 0 ≤ T) (hR : T < R) (flux : ∀ t ∈ Set.Icc 0 T, ∀ (x : ℝ), |F.val t x| ≤ E.val t x)
  (prod : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (z - R) (z + R), E.dt t x + F.dx t x ≤ C * E.val t x) :
  PhyslibElectromagnetism.Curved.Fast.localEnergy E z R T ≤
    Real.exp (C * T) * PhyslibElectromagnetism.Curved.Fast.localEnergy E z R 0
```

Hypotheses:

- `ho : IsOpen I`
- `hi : Set.Icc 0 T ⊆ I`
- `hT : 0 ≤ T`
- `hR : T < R`
- `flux : ∀ t ∈ Set.Icc 0 T, ∀ (x : ℝ), |F.val t x| ≤ E.val t x`
- `prod : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (z - R) (z + R), E.dt t x + F.dx t x ≤ C * E.val t x`
