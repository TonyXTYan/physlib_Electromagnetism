# Sharp obstruction at first characteristic crossing

Module `PhyslibElectromagnetism.Curved.FastBreaking`, source [`PhyslibElectromagnetism/Curved/FastBreaking.lean`](../../../PhyslibElectromagnetism/Curved/FastBreaking.lean).

The cone uniqueness theorem forces the right invariant of every
classical competitor to retain its initial value along the simple
rays up to the crossing time. Continuity extends this identity to
the crossing, where differentiability in the ray label contradicts
the vanishing Jacobian. A smooth nonvacuum example breaks at t = 1.

### `PhyslibElectromagnetism.Curved.Fast.C1.restrict`

Restrict time while preserving the underlying functions.

```lean
def PhyslibElectromagnetism.Curved.Fast.C1.restrict {I J : Set ℝ}
  (f : PhyslibElectromagnetism.Curved.Fast.C1 I) (h : J ⊆ I) :
  PhyslibElectromagnetism.Curved.Fast.C1 J
```

Definition:

```lean
def C1.restrict (f : C1 I) (h : J ⊆ I) : C1 J where
  val := f.val
  dt := f.dt
  dx := f.dx
  cont t ht := f.cont t (h ht)
  time t ht := f.time t (h ht)
  space t ht := f.space t (h ht)
  jet t ht := f.jet t (h ht)
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.restrict`

Classical solutions restrict to any smaller time set.

```lean
def PhyslibElectromagnetism.Curved.Fast.Classical.restrict {I J : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law}
  (F : PhyslibElectromagnetism.Curved.Fast.Classical L I) (h : J ⊆ I) :
  PhyslibElectromagnetism.Curved.Fast.Classical L J
```

Definition:

```lean
def Classical.restrict (F : Classical L I) (h : J ⊆ I) : Classical L J where
  R := F.R.restrict h
  S := F.S.restrict h
  ordered := F.ordered
  physical t ht := F.physical t (h ht)
```

### `PhyslibElectromagnetism.Curved.Fast.Data.breaking`

No classical solution with these initial data can include a positive
time T when the ray Jacobian first vanishes at ξ. Regularity is only
assumed on the preceding open strip J.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.breaking {I J : Set ℝ} {T ξ : ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ContDiff ℝ 1 D.R) (hT : 0 < T) (hJ : IsOpen J) (hi : Set.Ico 0 T ⊆ J)
  (reg : ∀ t ∈ J, ∃ «δ», PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ»)
  (zero : PhyslibElectromagnetism.Curved.Fast.jac D.V T ξ = 0) (inc : J ⊆ I) (last : T ∈ I) :
  ¬∃ G, ∀ (x : ℝ), G.R.val 0 x = D.R x ∧ G.S.val 0 x = D.S
```

Hypotheses:

- `h : ContDiff ℝ 1 D.R`
- `hT : 0 < T`
- `hJ : IsOpen J`
- `hi : Set.Ico 0 T ⊆ J`
- `reg : ∀ t ∈ J, ∃ «δ», PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ»`
- `zero : PhyslibElectromagnetism.Curved.Fast.jac D.V T ξ = 0`
- `inc : J ⊆ I`
- `last : T ∈ I`

### `PhyslibElectromagnetism.Curved.Fast.Data.compression`

A smooth compression wave bounded away from vacuum.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.compression : PhyslibElectromagnetism.Curved.Fast.Data
```

Definition:

```lean
def compression : Data where
  R x := 1 - 4/3 * tanh x
  S := -3
  diff x := (((tanh_rate x).const_mul (4/3)).const_sub 1).differentiableAt
  gap x := by linarith [tanh_lt_one x]
```

### `PhyslibElectromagnetism.Curved.Fast.Data.compression_smooth`

Smoothness of the concrete compression data.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.compression_smooth :
  ContDiff ℝ 1 PhyslibElectromagnetism.Curved.Fast.Data.compression.R
```

### `PhyslibElectromagnetism.Curved.Fast.Data.compression_regular`

The entire open unit time interval is free of crossing.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.compression_regular (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) :
  ∃ «δ»,
    PhyslibElectromagnetism.Curved.Fast.Regular
      PhyslibElectromagnetism.Curved.Fast.Data.compression.V t «δ»
```

Hypotheses:

- `ht : t ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Fast.Data.compression_breaks`

The compression data admit a classical solution on (−1,1), but
none on a time set extending that interval through t = 1.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Data.compression_breaks
  (L : PhyslibElectromagnetism.Curved.Fast.Law) :
  (∃ F,
      ∀ (x : ℝ),
        F.R.val 0 x = PhyslibElectromagnetism.Curved.Fast.Data.compression.R x ∧
          F.S.val 0 x = PhyslibElectromagnetism.Curved.Fast.Data.compression.S) ∧
    ¬∃ G,
        ∀ (x : ℝ),
          G.R.val 0 x = PhyslibElectromagnetism.Curved.Fast.Data.compression.R x ∧
            G.S.val 0 x = PhyslibElectromagnetism.Curved.Fast.Data.compression.S
```
