# Fixing the regular field of a static charge

Module `PhyslibElectromagnetism.Curved.LinetUniqueness`, source [`PhyslibElectromagnetism/Curved/LinetUniqueness.lean`](../../../PhyslibElectromagnetism/Curved/LinetUniqueness.lean).

Take the singular part to be the original Copson potential, with c = 0.
The entire correction is a regular axisymmetric vacuum solution on
r > 2M, including at the source. It is allowed an arbitrary constant
horizon potential and vanishes at infinity, both in angular L².
No radial or multipole ansatz for that correction is necessary.
The neutral-hole condition on a single inner sphere fixes its value,
its radial field, and hence the regular force at coincidence.

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.classify`

Any regular static vacuum potential with constant horizon trace,
vanishing trace at infinity and flux −4πA in the gradient convention is
exactly A/r. The two traces are limits of angular mean squares.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.classify {M r z s a : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) (hs : 2 * M < s) (A : ℝ)
  (hp : ∫ (y : ℝ) in -1..1, p s y = -2 * A)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0))
  (hr : 2 * M < r) (hz : z ∈ Set.Icc (-1) 1) : w r z = A / r ∧ p r z = -A
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hs : 2 * M < s`
- `hp : ∫ (y : ℝ) in -1..1, p s y = -2 * A`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
- `hr : 2 * M < r`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.coulomb`

Existence in the regular class. The potential A/r solves the
exterior equation and has the required two traces.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.coulomb {M : ℝ} (hM : 0 < M) (A : ℝ) :
  (PhyslibElectromagnetism.Curved.Copson.Vacuum M (fun t x => A / t) (fun x x_1 => -A)
      (fun x x_1 => 0) fun x x_1 => 0) ∧
    Filter.Tendsto
        (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t x => A / t - A / (2 * M))
        (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0) ∧
      Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t x => A / t)
        Filter.atTop (nhds 0)
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.linet_unique`

Neutrality of one inner sphere determines the entire regular
correction to the bare Copson kernel. The correction need not have
been specified as a monopole.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.linet_unique {M b r z s a q : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) (hs : 2 * M < s)
  (hsb : s < b)
  (hc :
    PhyslibElectromagnetism.Curved.Copson.enclosed M b q 0 s - (∫ (y : ℝ) in -1..1, p s y) / 2 = 0)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0))
  (hr : 2 * M < r) (hz : z ∈ Set.Icc (-1) 1) : w r z = q / b * M / r ∧ p r z = -(q / b * M)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hs : 2 * M < s`
- `hsb : s < b`
- `hc : PhyslibElectromagnetism.Curved.Copson.enclosed M b q 0 s - (∫ (y : ℝ) in -1..1, p s y) / 2 = 0`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
- `hr : 2 * M < r`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.Copson.Vacuum.regular_force`

The regular force −q ∂ᵣw at the particle equals the symmetric
point-splitting limit. The measured force is fixed by the boundary
conditions on a general regular axisymmetric addition to Copson.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.Vacuum.regular_force {M b s a q : ℝ} {w p u d : ℝ → ℝ → ℝ}
  (h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d) (hM : 0 < M) (hs : 2 * M < s)
  (hsb : s < b)
  (hc :
    PhyslibElectromagnetism.Curved.Copson.enclosed M b q 0 s - (∫ (y : ℝ) in -1..1, p s y) / 2 = 0)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)) :
  -q * deriv (fun t => w t 1) b = q ^ 2 * M / b ^ 3 ∧
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.average M b q M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-q * deriv (fun t => w t 1) b))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hM : 0 < M`
- `hs : 2 * M < s`
- `hsb : s < b`
- `hc : PhyslibElectromagnetism.Curved.Copson.enclosed M b q 0 s - (∫ (y : ℝ) in -1..1, p s y) / 2 = 0`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
