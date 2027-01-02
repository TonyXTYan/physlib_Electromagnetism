# Estimates for a pair of horizon coordinates

Module `PhyslibElectromagnetism.Curved.HorizonRates`, source [`PhyslibElectromagnetism/Curved/HorizonRates.lean`](../../../PhyslibElectromagnetism/Curved/HorizonRates.lean).

For varying U and V with UV tending to a finite limit, control of the
logarithmic rate of either component or of their ratio suffices to
bound both magnitudes. These alternatives will handle the two signs
of radial momentum as well as critical orbits.

### `PhyslibElectromagnetism.Curved.Kruskal.logRate`

Logarithmic rate of an individual signed horizon coordinate.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.logRate (V : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
def logRate (V : ℝ → ℝ) (t : ℝ) := deriv V t / V t
```

### `PhyslibElectromagnetism.Curved.Kruskal.live`

Eventual smoothness to first order and nonvanishing.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.live (T : ℝ) (V : ℝ → ℝ) : Prop
```

Definition:

```lean
def live (T : ℝ) (V : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[<] T, DifferentiableAt ℝ V t ∧ V t ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.ends`

Both coordinate magnitudes have finite limits.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.ends (T : ℝ) (U V : ℝ → ℝ) : Prop
```

Definition:

```lean
def ends (T : ℝ) (U V : ℝ → ℝ) :=
  ∃ u v, Tendsto (fun t => |U t|) (𝓝[<] T) (𝓝 u) ∧ Tendsto (fun t => |V t|) (𝓝[<] T) (𝓝 v)
```

### `PhyslibElectromagnetism.Curved.Kruskal.one_rate`

A regular logarithmic rate on either branch controls the other by UV.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.one_rate {T z c : ℝ} {U V : ℝ → ℝ}
  (hu : PhyslibElectromagnetism.Curved.Kruskal.live T U)
  (hz : Filter.Tendsto (fun t => U t * V t) (nhdsWithin T (Set.Iio T)) (nhds z))
  (h :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Kruskal.logRate U) (nhdsWithin T (Set.Iio T))
      (nhds c)) :
  PhyslibElectromagnetism.Curved.Kruskal.ends T U V
```

Hypotheses:

- `hu : PhyslibElectromagnetism.Curved.Kruskal.live T U`
- `hz : Filter.Tendsto (fun t => U t * V t) (nhdsWithin T (Set.Iio T)) (nhds z)`
- `h : Filter.Tendsto (PhyslibElectromagnetism.Curved.Kruskal.logRate U) (nhdsWithin T (Set.Iio T)) (nhds c)`

### `PhyslibElectromagnetism.Curved.Kruskal.difference_rate`

The difference of the two rates suffices even when neither rate
is bounded separately, as at a critical bifurcation crossing.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.difference_rate {T z c : ℝ} {U V : ℝ → ℝ}
  (hu : PhyslibElectromagnetism.Curved.Kruskal.live T U)
  (hv : PhyslibElectromagnetism.Curved.Kruskal.live T V)
  (hz : Filter.Tendsto (fun t => U t * V t) (nhdsWithin T (Set.Iio T)) (nhds z))
  (h :
    Filter.Tendsto
      (fun t =>
        PhyslibElectromagnetism.Curved.Kruskal.logRate U t -
          PhyslibElectromagnetism.Curved.Kruskal.logRate V t)
      (nhdsWithin T (Set.Iio T)) (nhds c)) :
  PhyslibElectromagnetism.Curved.Kruskal.ends T U V
```

Hypotheses:

- `hu : PhyslibElectromagnetism.Curved.Kruskal.live T U`
- `hv : PhyslibElectromagnetism.Curved.Kruskal.live T V`
- `hz : Filter.Tendsto (fun t => U t * V t) (nhdsWithin T (Set.Iio T)) (nhds z)`
- `h : Filter.Tendsto (fun t => PhyslibElectromagnetism.Curved.Kruskal.logRate U t - PhyslibElectromagnetism.Curved.Kruskal.logRate V t) (nhdsWithin T (Set.Iio T)) (nhds c)`
