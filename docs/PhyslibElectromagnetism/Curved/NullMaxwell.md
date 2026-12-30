# The axial electromagnetic impulse in a Schwarzschild null chart

Module `PhyslibElectromagnetism.Curved.NullMaxwell`, source [`PhyslibElectromagnetism/Curved/NullMaxwell.lean`](../../../PhyslibElectromagnetism/Curved/NullMaxwell.lean).

With source tortoise distance a, put Aφ = R Uℓ(cos θ)/2 in the
causal interior. Here R is constructed by the null Volterra series
and Uℓ is the axial Maxwell harmonic. We differentiate A in the
four-dimensional chart, raise both indices and verify every vacuum
Maxwell equation. The reduced wave impulse has a weak source on the
characteristic corner. The classical statements here exclude the
wavefront after imposing retardation.

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.mode`

Scalar amplitude times its angular factor in null coordinates.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.mode (Y : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def mode (Y : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x : SpaceTime 3) :=
  Y (x U,x V) * g (x P)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.potential`

Interior potential continued smoothly through the characteristic
edges before applying the causal support condition.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.potential (M a : ℝ) (l : ℕ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (M a : ℝ) (l : ℕ) (x : SpaceTime 3) (i : Idx) :=
  if i = F then mode (fun z => riemann (barrier M l) (a,z) / 2) (profile l) x else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded`

The retarded potential with the actual front discontinuity.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded (M a : ℝ) (l : ℕ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def retarded (M a : ℝ) (l : ℕ) (x : SpaceTime 3) (i : Idx) :=
  if i = F then green (barrier M l) a (x U) (x V) * profile l (x P) else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.smooth_potential`

Smoothness of all components of the interior potential.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.smooth_potential {M : ℝ} {l : ℕ} (hM : 0 < M)
  (hl : 0 < l) (a : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) :
  ContDiff ℝ 2 fun y => PhyslibElectromagnetism.Curved.NullGreen.Chart.potential M a l y i
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.vacuum`

The interior continuation is an exact source-free solution of both
Maxwell equations evaluated as four-dimensional chart derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.vacuum {M : ℝ} {l : ℕ} {x : SpaceTime} (hM : 0 < M)
  (hl : 0 < l) (a : ℝ) (hs : 0 < Real.sin (x.val 3 (Sum.inr 1))) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.NullGreen.Chart.potential M a l))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux
            (PhyslibElectromagnetism.Curved.NullGreen.Chart.volume M a)
            (PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse M a)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.NullGreen.Chart.potential M a l)))
          x j =
        0
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `hs : 0 < Real.sin (x.val 3 (Sum.inr 1))`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.outside`

The retarded field vanishes strictly outside the causal future.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.outside {x : SpaceTime} (M a : ℝ) (l : ℕ)
  (hx : x.val 3 (Sum.inl 0) < 0 ∨ x.val 3 (Sum.inr 0) < 0) :
  PhyslibElectromagnetism.Curved.field
      (PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded M a l) =ᶠ[nhds x]
    0
```

Hypotheses:

- `hx : x.val 3 (Sum.inl 0) < 0 ∨ x.val 3 (Sum.inr 0) < 0`

### `PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded_vacuum`

Maxwell's homogeneous and inhomogeneous equations for the
causal impulse strictly inside the future null cone.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded_vacuum {M : ℝ} {l : ℕ} {x : SpaceTime}
  (hM : 0 < M) (hl : 0 < l) (a : ℝ) (hs : 0 < Real.sin (x.val 3 (Sum.inr 1)))
  (hu : 0 < x.val 3 (Sum.inl 0)) (hv : 0 < x.val 3 (Sum.inr 0)) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field
        (PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded M a l))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux
            (PhyslibElectromagnetism.Curved.NullGreen.Chart.volume M a)
            (PhyslibElectromagnetism.Curved.NullGreen.Chart.inverse M a)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded M a l)))
          x j =
        0
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `hs : 0 < Real.sin (x.val 3 (Sum.inr 1))`
- `hu : 0 < x.val 3 (Sum.inl 0)`
- `hv : 0 < x.val 3 (Sum.inr 0)`
