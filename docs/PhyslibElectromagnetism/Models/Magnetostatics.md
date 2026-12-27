# Steady filament currents in vacuum

Module `PhyslibElectromagnetism.Models.Magnetostatics`, source [`PhyslibElectromagnetism/Models/Magnetostatics.lean`](../../../PhyslibElectromagnetism/Models/Magnetostatics.lean).

Take the Biot–Savart and Neumann integrands as inputs in right-handed
Cartesian SI coordinates. Lengths are in metres, current in amperes,
μ in H/m, magnetic field in tesla and mutual inductance in henries.

For a straight segment the longitudinal coordinate u increases along the
current, with u = 0 at the perpendicular foot on its supporting line.
The observation point lies at perpendicular distance h > 0. Take the
positive field direction along the unit tangent crossed with the unit
perpendicular towards the observer. The calculation is for one contribution
to the field of a closed circuit. The wires have no cross-sectional area.

### `PhyslibElectromagnetism.Magnetostatics.endpoint`

Endpoint factor for an observer at perpendicular distance h > 0.

```lean
def PhyslibElectromagnetism.Magnetostatics.endpoint (h u : ℝ) : ℝ
```

Definition:

```lean
def endpoint (h u : ℝ) : ℝ := u / (h * √(h^2+u^2))
```

### `PhyslibElectromagnetism.Magnetostatics.endpoint_deriv`

The Biot–Savart integrand without μI/(4π) is the derivative of the
endpoint factor whenever the observer is off the supporting line.

```lean
theorem PhyslibElectromagnetism.Magnetostatics.endpoint_deriv (h u : ℝ) (hh : 0 < h) :
  HasDerivAt (PhyslibElectromagnetism.Magnetostatics.endpoint h) (h / √(h ^ 2 + u ^ 2) ^ 3) u
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibElectromagnetism.Magnetostatics.segment_field`

Exact signed field of a finite straight segment, with oriented
endpoints a and b and nonzero perpendicular distance h.

```lean
theorem PhyslibElectromagnetism.Magnetostatics.segment_field (μ I a b h : ℝ) (hh : 0 < h) :
  ∫ (u : ℝ) in a..b, μ * I / (4 * Real.pi) * (h / √(h ^ 2 + u ^ 2) ^ 3) =
    μ * I / (4 * Real.pi) *
      (PhyslibElectromagnetism.Magnetostatics.endpoint h b -
        PhyslibElectromagnetism.Magnetostatics.endpoint h a)
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibElectromagnetism.Magnetostatics.neumann`

Neumann contribution of two oriented C¹ arcs on [0,1]. For a closed
piecewise smooth loop sum over the disjoint pairs of arcs across the loops.

```lean
def PhyslibElectromagnetism.Magnetostatics.neumann (μ : ℝ) (p q : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ
```

Definition:

```lean
def neumann (μ : ℝ) (p q : ℝ → Vec) : ℝ :=
  μ / (4 * π) * ∫ u in Icc (0 : ℝ) 1, ∫ v in Icc (0 : ℝ) 1,
    inner ℝ (deriv p u) (deriv q v) / ‖p u - q v‖
```

### `PhyslibElectromagnetism.Magnetostatics.neumann_reciprocity`

Reciprocity for disjoint C¹ arcs. Continuity on the compact parameter
square gives the integrability needed to interchange the two integrals.
Closedness is unnecessary for the individual contributions.

```lean
theorem PhyslibElectromagnetism.Magnetostatics.neumann_reciprocity (μ : ℝ)
  (p q : ℝ → EuclideanSpace ℝ (Fin 3)) (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
  (apart : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Icc 0 1, p u ≠ q v) :
  PhyslibElectromagnetism.Magnetostatics.neumann μ p q =
    PhyslibElectromagnetism.Magnetostatics.neumann μ q p
```

Hypotheses:

- `hp : ContDiff ℝ 1 p`
- `hq : ContDiff ℝ 1 q`
- `apart : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Icc 0 1, p u ≠ q v`
