# Uniqueness of the Schwarzschild electrostatic potential

Module `PhyslibElectromagnetism.Curved.ElectrostaticUniqueness`, source [`PhyslibElectromagnetism/Curved/ElectrostaticUniqueness.lean`](../../../PhyslibElectromagnetism/Curved/ElectrostaticUniqueness.lean).

A difference of two solutions with the same singular part should solve
the source-free equation throughout the exterior. We take this regularity
as a hypothesis. In z = cos θ we integrate the polar divergence by parts,
including both poles. The radial flux paired with the potential is
monotone. This yields uniqueness for matching boundary traces without
assuming separation into multipoles or any falloff of radial derivatives.

### `PhyslibElectromagnetism.Curved.Copson.Vacuum`

Regular axisymmetric potential difference on the entire exterior.
Here p is r² times the radial derivative, u is the z derivative and d
is the angular divergence. Joint continuity up to the axis ensures the
angular integration by parts has no polar source terms.

```lean
structure PhyslibElectromagnetism.Curved.Copson.Vacuum (M : ℝ) (w p u d : ℝ → ℝ → ℝ) : Prop
```

Definition:

```lean
structure Vacuum (M : ℝ) (w p u d : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn w.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  radialFlux : ContinuousOn p.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  polar : ContinuousOn u.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  divergence : ContinuousOn d.uncurry (Ioi (2*M) ×ˢ Icc (-1) 1)
  dr : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (fun t => w t z) (p r z / r^2) r
  dz : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (w r) (u r z) z
  flux : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1,
    HasDerivAt (fun y => (1-y^2) * r / (r-2*M) * u r y) (d r z) z
  gauss : ∀ r, 2*M < r → ∀ z ∈ Icc (-1) 1, HasDerivAt (fun t => p t z) (-d r z) r
```

### `PhyslibElectromagnetism.Curved.Copson.discrepancy`

Integrated squared difference of potential on a sphere, divided by 2π.

```lean
def PhyslibElectromagnetism.Curved.Copson.discrepancy (w : ℝ → ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def discrepancy (w : ℝ → ℝ → ℝ) (r : ℝ) := ∫ z in (-1 : ℝ)..1, w r z ^ 2
```

### `PhyslibElectromagnetism.Curved.Copson.pairing`

The boundary term in the radial energy identity, divided by 2π.

```lean
def PhyslibElectromagnetism.Curved.Copson.pairing (w p : ℝ → ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
def pairing (w p : ℝ → ℝ → ℝ) (r : ℝ) := ∫ z in (-1 : ℝ)..1, w r z * p r z
```

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.discrepancy_deriv`

The sign of the squared discrepancy's derivative is controlled by the pairing.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.discrepancy_deriv {M r : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) (hr : 2 * M < r) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.discrepancy w)
    (2 * (1 / r ^ 2) * PhyslibElectromagnetism.Curved.Copson.pairing w p r) r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.pairing_deriv`

Green's identity on a sphere. Both radial and angular energies have
positive sign in the exterior.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.pairing_deriv {M r : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) (hr : 2 * M < r) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.pairing w p)
    (∫ (z : ℝ) in -1..1, 1 / r ^ 2 * p r z ^ 2 + (1 - z ^ 2) * r / (r - 2 * M) * u r z ^ 2) r
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hr : 2 * M < r`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.pairing_mono`

The integral of potential times radial flux is monotone outwards.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.pairing_mono {M : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) :
  MonotoneOn (PhyslibElectromagnetism.Curved.Copson.pairing w p) (Set.Ioi (2 * M))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.dirichlet`

A regular source-free field with zero potential traces in angular L²
at the horizon and at infinity vanishes, including at both poles.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.dirichlet {M r z : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0))
  (hr : 2 * M < r) (hz : z ∈ Set.Icc (-1) 1) : w r z = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
- `hr : 2 * M < r`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.neutral`

A single sphere with zero net flux eliminates the free monopole.
The potential need only approach *some* constant at the horizon in
angular L², with its additive gauge fixed by decay at infinity.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.neutral {M r z : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) {s a : ℝ}
  (hs : 2 * M < s) (hq : ∫ (z : ℝ) in -1..1, p s z = 0)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0))
  (hr : 2 * M < r) (hz : z ∈ Set.Icc (-1) 1) : w r z = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hs : 2 * M < s`
- `hq : ∫ (z : ℝ) in -1..1, p s z = 0`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
- `hr : 2 * M < r`
- `hz : z ∈ Set.Icc (-1) 1`
