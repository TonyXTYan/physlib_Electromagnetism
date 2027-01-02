# Convergent infinite superpositions on an open chart

Module `PhyslibElectromagnetism.Curved.WeightedSeries`, source [`PhyslibElectromagnetism/Curved/WeightedSeries.lean`](../../../PhyslibElectromagnetism/Curved/WeightedSeries.lean).

An exhaustion by compact sets gives a common positive sequence of
amplitude bounds for any countable family of C¹ fields. The bounds need
only hold eventually. This allows arbitrary changes to finitely many
coefficients, for instance to ensure a nonzero field at a given event.

### `PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal`

Absolute convergence at each point and normal convergence of
the first derivatives in a neighbourhood of each point.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal (U : Set SpaceTime)
  (F : ℕ → SpaceTime → PhyslibElectromagnetism.Curved.Tensor) : Prop
```

Definition:

```lean
def LocallyNormal (U : Set (SpaceTime 3)) (F : ℕ → SpaceTime 3 → Tensor) : Prop :=
  ∀ x ∈ U, (∀ i j, Summable fun n => F n x i j) ∧
    ∃ s, x ∈ s ∧ IsOpen s ∧ IsPreconnected s ∧ s ⊆ U ∧ Normal s F
```

### `PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder`

Sufficient local regularity to choose convergent coefficients.

```lean
def PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder (U : Set SpaceTime)
  (F : ℕ → SpaceTime → PhyslibElectromagnetism.Curved.Tensor) : Prop
```

Definition:

```lean
def FirstOrder (U : Set (SpaceTime 3)) (F : ℕ → SpaceTime 3 → Tensor) : Prop :=
  ∀ n, ∀ x ∈ U, ∀ i j, ContDiffAt ℝ 1 (fun y => F n y i j) x
```

### `PhyslibElectromagnetism.Curved.SphericalWave.normal_weights`

Every sequence of C¹ fields on an open chart admits strictly
positive bounds on all coefficients. Every sequence obeying the bounds
outside a finite set gives an absolutely convergent field and locally
uniformly summable derivatives throughout the chart.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.normal_weights {U : Set SpaceTime}
  {F : ℕ → SpaceTime → PhyslibElectromagnetism.Curved.Tensor} (ho : IsOpen U)
  (hF : PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder U F) :
  ∃ w,
    (∀ (n : ℕ), 0 < w n ∧ w n ≤ (1 / 2) ^ n) ∧
      ∀ (a : ℕ → ℝ),
        (∀ᶠ (n : ℕ) in Filter.atTop, ‖a n‖ ≤ w n) →
          PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal U fun n => a n • F n
```

Hypotheses:

- `ho : IsOpen U`
- `hF : PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder U F`

### `PhyslibElectromagnetism.Curved.SphericalWave.nonzero_series`

Choose positive coefficients for all terms so that one specified
component of the sum is nonzero. If the first choice cancels, changing
just the first coefficient suffices.

```lean
theorem PhyslibElectromagnetism.Curved.SphericalWave.nonzero_series {U : Set SpaceTime}
  {F : ℕ → SpaceTime → PhyslibElectromagnetism.Curved.Tensor} (ho : IsOpen U)
  (hF : PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder U F) {x : SpaceTime} (hx : x ∈ U)
  {i j : PhyslibElectromagnetism.Curved.Idx} (h₀ : F 0 x i j ≠ 0) :
  ∃ a,
    (∀ (n : ℕ), 0 < a n) ∧
      (∀ᶠ (n : ℕ) in Filter.atTop, ‖a n‖ ≤ (1 / 2) ^ n) ∧
        (PhyslibElectromagnetism.Curved.SphericalWave.LocallyNormal U fun n => a n • F n) ∧
          PhyslibElectromagnetism.Curved.SphericalWave.series (fun n => a n • F n) x i j ≠ 0
```

Hypotheses:

- `ho : IsOpen U`
- `hF : PhyslibElectromagnetism.Curved.SphericalWave.FirstOrder U F`
- `hx : x ∈ U`
- `h₀ : F 0 x i j ≠ 0`
