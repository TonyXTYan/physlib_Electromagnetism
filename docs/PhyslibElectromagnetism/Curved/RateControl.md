# Control of the two signed horizon coordinates

Module `PhyslibElectromagnetism.Curved.RateControl`, source [`PhyslibElectromagnetism/Curved/RateControl.lean`](../../../PhyslibElectromagnetism/Curved/RateControl.lean).

Combining the radial mass shell with the advanced time equation
controls both magnitudes, with no assumption about the finiteness
of the Boyer–Lindquist or advanced time coordinate.

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.rest_limit`

The remainder has a finite limit provided the other horizon
is excluded from the limiting radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.rest_limit {M h T r₀ j₀ w₀ : ℝ} {r j w : ℝ → ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals)
  (hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds r₀))
  (hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds j₀))
  (hw : Filter.Tendsto w (nhdsWithin T (Set.Iio T)) (nhds w₀)) (ho : r₀ + h - 2 * M ≠ 0)
  (hp : 0 < j₀) (a Q : ℝ) :
  Filter.Tendsto (fun t => g.rest M a Q h (r t) (j t) (w t)) (nhdsWithin T (Set.Iio T))
    (nhds (g.rest M a Q h r₀ j₀ w₀))
```

Hypotheses:

- `hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds r₀)`
- `hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds j₀)`
- `hw : Filter.Tendsto w (nhdsWithin T (Set.Iio T)) (nhds w₀)`
- `ho : r₀ + h - 2 * M ≠ 0`
- `hp : 0 < j₀`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates.control`

A nondegenerate orbit with finite limiting inverse Σ and limiting
radius away from the opposite horizon has finite U,V magnitudes.
This includes critical timelike encounters with the bifurcation.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates.control {M a Q h T r₀ j₀ : ℝ}
  {r j w U V : ℝ → ℝ} {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals}
  (v : g.Rates M a Q h T r j w U V) (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (m : g.Motion M a Q T r j w) (hk : g.μ * h ^ 2 + g.K ≠ 0)
  (hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds j₀))
  (hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds r₀)) (ho : r₀ + h - 2 * M ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.ends T U V
```

Hypotheses:

- `v : g.Rates M a Q h T r j w U V`
- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `m : g.Motion M a Q T r j w`
- `hk : g.μ * h ^ 2 + g.K ≠ 0`
- `hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds j₀)`
- `hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds r₀)`
- `ho : r₀ + h - 2 * M ≠ 0`
