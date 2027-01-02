# Finite affine endpoints

Module `PhyslibElectromagnetism.Curved.AffineEnd`, source [`PhyslibElectromagnetism/Curved/AffineEnd.lean`](../../../PhyslibElectromagnetism/Curved/AffineEnd.lean).

A finite parameter interval and an eventual derivative bound yield a
finite limit. A nonzero limiting velocity rules out arbitrarily late
returns to a fixed value. We use this twice at a critical horizon,
first for the radial momentum and then for the radius.

### `PhyslibElectromagnetism.Curved.Kruskal.finite_end`

A uniform derivative bound near the finite upper end of an open
interval gives a finite limit. No derivative at the endpoint is used.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.finite_end {T : ℝ} {r v : ℝ → ℝ}
  (hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t)
  (hb : ∃ C, ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), |v t| ≤ C) :
  ∃ b, Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds b)
```

Hypotheses:

- `hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t`
- `hb : ∃ C, ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), |v t| ≤ C`

### `PhyslibElectromagnetism.Curved.Kruskal.limit_end`

A finite limiting derivative is sufficient for continuation of a coordinate.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.limit_end {T c : ℝ} {r v : ℝ → ℝ}
  (hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t)
  (hv : Filter.Tendsto v (nhdsWithin T (Set.Iio T)) (nhds c)) :
  ∃ b, Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds b)
```

Hypotheses:

- `hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t`
- `hv : Filter.Tendsto v (nhdsWithin T (Set.Iio T)) (nhds c)`

### `PhyslibElectromagnetism.Curved.Kruskal.final_side`

A nonstationary tail can meet each level at most once.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.final_side {T : ℝ} {r v : ℝ → ℝ}
  (hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t)
  (hv : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), v t ≠ 0) (c : ℝ) :
  ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ c
```

Hypotheses:

- `hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (v t) t`
- `hv : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), v t ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.log_end`

Controlling a logarithmic derivative prevents vanishing or blow-up
of the coordinate magnitude in finite time.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.log_end {T c : ℝ} {r d : ℝ → ℝ}
  (hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (d t) t)
  (hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ 0)
  (hv : Filter.Tendsto (fun t => d t / r t) (nhdsWithin T (Set.Iio T)) (nhds c)) :
  ∃ b, 0 < b ∧ Filter.Tendsto (fun t => |r t|) (nhdsWithin T (Set.Iio T)) (nhds b)
```

Hypotheses:

- `hd : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), HasDerivAt r (d t) t`
- `hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ 0`
- `hv : Filter.Tendsto (fun t => d t / r t) (nhdsWithin T (Set.Iio T)) (nhds c)`
