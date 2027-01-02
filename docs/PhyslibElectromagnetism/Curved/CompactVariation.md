# Differentiating an action on a compact test region

Module `PhyslibElectromagnetism.Curved.CompactVariation`, source [`PhyslibElectromagnetism/Curved/CompactVariation.lean`](../../../PhyslibElectromagnetism/Curved/CompactVariation.lean).

Continuity in the chart point and C¹ dependence on the variation
parameter suffice. Requiring differentiability in the chart point of
the Ricci tensor would impose an extra metric derivative. We use a
compact tube to obtain a common parameter neighbourhood for all events.

### `PhyslibElectromagnetism.Curved.Gravity.Parametric`

Continuous density with a jointly continuous parameter derivative.
The set W is a region of parameter-event pairs.

```lean
structure PhyslibElectromagnetism.Curved.Gravity.Parametric (W : Set (ℝ × SpaceTime))
  (f : ℝ → SpaceTime → ℝ) : Prop
```

Definition:

```lean
structure Parametric (W : Set (ℝ × SpaceTime 3)) (f : ℝ → SpaceTime 3 → ℝ) : Prop where
  value : ContinuousOn f.uncurry W
  diff : ∀ z ∈ W, DifferentiableAt ℝ (fun s => f s z.2) z.1
  slope : ContinuousOn (fun z => deriv (fun s => f s z.2) z.1) W
```

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.fixed`

A continuous field independent of the variation parameter has zero parameter derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.fixed {W : Set (ℝ × SpaceTime)}
  {a : SpaceTime → ℝ} (ha : ContinuousOn (fun z => a z.2) W) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun x => a
```

Hypotheses:

- `ha : ContinuousOn (fun z => a z.2) W`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.const`

A constant density satisfies the parameter regularity conditions on any region.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.const {W : Set (ℝ × SpaceTime)} (a : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun x x_1 => a
```

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.parameter`

The variation parameter itself is jointly continuous and has derivative one.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.parameter {W : Set (ℝ × SpaceTime)} :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => s
```

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.add`

Parameter regularity is preserved by adding two densities.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.add {W : Set (ℝ × SpaceTime)}
  {f g : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => f s x + g s x
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.sub`

Parameter regularity is preserved by subtracting two densities.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.sub {W : Set (ℝ × SpaceTime)}
  {f g : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => f s x - g s x
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.mul`

The product rule preserves joint continuity of the parameter derivative.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.mul {W : Set (ℝ × SpaceTime)}
  {f g : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f)
  (hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => f s x * g s x
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hg : PhyslibElectromagnetism.Curved.Gravity.Parametric W g`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.inv`

The reciprocal has a continuous parameter derivative on a region without zeros.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.inv {W : Set (ℝ × SpaceTime)}
  {f : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f)
  (hn : ∀ z ∈ W, f z.1 z.2 ≠ 0) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => (f s x)⁻¹
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hn : ∀ z ∈ W, f z.1 z.2 ≠ 0`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.sqrt`

Taking the square root preserves parameter regularity on a strictly positive region.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.sqrt {W : Set (ℝ × SpaceTime)}
  {f : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f)
  (hn : ∀ z ∈ W, 0 < f z.1 z.2) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => √(f s x)
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hn : ∀ z ∈ W, 0 < f z.1 z.2`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.div_const`

Scaling a density by a constant divisor preserves parameter regularity.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.div_const {W : Set (ℝ × SpaceTime)}
  {f : ℝ → SpaceTime → ℝ} (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f) (c : ℝ) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun s x => f s x / c
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.sum`

Finite sums of densities preserve parameter regularity, as needed for contractions.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.sum.{u_1} {W : Set (ℝ × SpaceTime)} {ι : Type u_1}
  (s : Finset ι) {a : ι → ℝ → SpaceTime → ℝ}
  (h : ∀ (i : ι), PhyslibElectromagnetism.Curved.Gravity.Parametric W (a i)) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun t x => ∑ i ∈ s, a i t x
```

Hypotheses:

- `h : ∀ (i : ι), PhyslibElectromagnetism.Curved.Gravity.Parametric W (a i)`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.prod`

Finite products preserve parameter regularity, as needed for the determinant.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.prod.{u_1} {W : Set (ℝ × SpaceTime)}
  {ι : Type u_1} (s : Finset ι) {a : ι → ℝ → SpaceTime → ℝ}
  (h : ∀ (i : ι), PhyslibElectromagnetism.Curved.Gravity.Parametric W (a i)) :
  PhyslibElectromagnetism.Curved.Gravity.Parametric W fun t x => ∏ i ∈ s, a i t x
```

Hypotheses:

- `h : ∀ (i : ι), PhyslibElectromagnetism.Curved.Gravity.Parametric W (a i)`

### `PhyslibElectromagnetism.Curved.Gravity.Parametric.integral`

The parameter derivative commutes with integration over K. The
neighbourhood in the parameter is obtained from compactness, so the
pointwise derivative formula is sufficient at zero.

```lean
theorem PhyslibElectromagnetism.Curved.Gravity.Parametric.integral {W : Set (ℝ × SpaceTime)}
  {f : ℝ → SpaceTime → ℝ} {K : Set SpaceTime} {d : SpaceTime → ℝ}
  (hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f) (hw : IsOpen W) (hc : IsCompact K)
  (hk : ∀ x ∈ K, (0, x) ∈ W) (hd : ∀ x ∈ K, HasDerivAt (fun s => f s x) (d x) 0) :
  HasDerivAt (fun s => ∫ (x : SpaceTime) in K, f s x) (∫ (x : SpaceTime) in K, d x) 0
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Gravity.Parametric W f`
- `hw : IsOpen W`
- `hc : IsCompact K`
- `hk : ∀ x ∈ K, (0, x) ∈ W`
- `hd : ∀ x ∈ K, HasDerivAt (fun s => f s x) (d x) 0`
