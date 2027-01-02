# Joint regularity of the null wave amplitude

Module `PhyslibElectromagnetism.Curved.NullRegularity`, source [`PhyslibElectromagnetism/Curved/NullRegularity.lean`](../../../PhyslibElectromagnetism/Curved/NullRegularity.lean).

Fix the source position. Integrating along the two characteristic
directions turns continuity of the first partials into a Fréchet
derivative. For a C¹ potential the integral expressions for those
partials then give C² regularity. This supplies the differentiability
needed for the four-dimensional Maxwell field in the cone interior.

### `PhyslibElectromagnetism.Curved.NullGreen.gradient_c1`

For a continuously differentiable barrier both characteristic
derivatives have continuous first Fréchet derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.gradient_c1 {V : ℝ → ℝ} {C : ℝ} (hv : ContDiff ℝ 1 V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a : ℝ) :
  (ContDiff ℝ 1 fun x => PhyslibElectromagnetism.Curved.NullGreen.du V (a, x)) ∧
    ContDiff ℝ 1 fun x => PhyslibElectromagnetism.Curved.NullGreen.dv V (a, x)
```

Hypotheses:

- `hv : ContDiff ℝ 1 V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.riemann_c2`

The fixed-source amplitude is C² jointly in both observation
coordinates, including across the two edges before causal truncation.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.riemann_c2 {V : ℝ → ℝ} {C : ℝ} (hv : ContDiff ℝ 1 V)
  (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C) (a : ℝ) :
  ContDiff ℝ 2 fun x => PhyslibElectromagnetism.Curved.NullGreen.riemann V (a, x)
```

Hypotheses:

- `hv : ContDiff ℝ 1 V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`

### `PhyslibElectromagnetism.Curved.NullGreen.areal_c1`

The Schwarzschild areal radius is C¹ along the whole tortoise line.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.areal_c1 {M : ℝ} (hM : 0 < M) :
  ContDiff ℝ 1 (PhyslibElectromagnetism.Curved.NullGreen.areal M)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.NullGreen.barrier_c1`

The Schwarzschild spin-one potential meets the C¹ requirement.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.barrier_c1 {M : ℝ} (hM : 0 < M) (l : ℕ) :
  ContDiff ℝ 1 (PhyslibElectromagnetism.Curved.NullGreen.barrier M l)
```

Hypotheses:

- `hM : 0 < M`
