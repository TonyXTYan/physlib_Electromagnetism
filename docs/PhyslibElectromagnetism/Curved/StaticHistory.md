# Static vacuum history and electrostatic point splitting

Module `PhyslibElectromagnetism.Curved.StaticHistory`, source [`PhyslibElectromagnetism/Curved/StaticHistory.lean`](../../../PhyslibElectromagnetism/Curved/StaticHistory.lean).

This is a conditional matching theorem. The proper-time cut is fixed.
Suppose that, up to a local C² gauge, the integrated interior potential
per unit source charge is the regular static vacuum addition to the
bare Copson solution. Impose a neutral hole, a constant horizon trace
and decay at infinity. These hypotheses determine the integrated field
and the radial self-force, with no numerical tail input. Derivation of
the static vacuum representation from a retarded Green bitensor remains
a separate problem.

### `PhyslibElectromagnetism.Curved.SelfForce.Static.static_matching`

For a dominated history with a static regular vacuum representative,
an inner neutral sphere and the two L² traces force the measured reaction
to equal the Smith–Will limit from symmetric splitting at b ± s in areal
radius. The angular cosine z can use a rotated polar axis.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.Static.static_matching {M a s τ : ℝ} (q : ℝ)
  {x : SpaceTime} (h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x)
  {K : PhyslibElectromagnetism.Curved.SelfForce.Kernel}
  (hd :
    PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ
      (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
  {w p u d : ℝ → ℝ → ℝ} (hv : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d)
  (hs : 2 * M < s) (hb : s < GeneralRelativity.Metrics.Spherical.radius x)
  (hc :
    PhyslibElectromagnetism.Curved.Copson.enclosed M (GeneralRelativity.Metrics.Spherical.radius x)
          1 0 s -
        (∫ (y : ℝ) in -1..1, p s y) / 2 =
      0)
  (hH :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a)
      (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0))
  (hfar :
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0))
  {χ z : SpaceTime → ℝ}
  (hχ : ContDiffAt ℝ 2 χ (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ))
  (he :
    ∀ᶠ (y : SpaceTime) in nhds (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ),
      z y ∈ Set.Icc (-1) 1 ∧
        ∀ (j : PhyslibElectromagnetism.Curved.Idx),
          PhyslibElectromagnetism.Curved.SelfForce.history K τ y j =
            (if j = Sum.inl 0 then -w (GeneralRelativity.Metrics.Spherical.radius y) (z y) else 0) +
              SpaceTime.deriv j χ y) :
  (∀ (i j : PhyslibElectromagnetism.Curved.Idx),
      ∫ (t : ℝ) in Set.Iio τ,
          PhyslibElectromagnetism.Curved.field (fun y => K y t)
            (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ) i j =
        PhyslibElectromagnetism.Curved.Radial.radial
          (M / GeneralRelativity.Metrics.Spherical.radius x ^ 3) i j) ∧
    PhyslibElectromagnetism.Curved.SelfForce.Static.measured M q K x τ =
        q ^ 2 * M / GeneralRelativity.Metrics.Spherical.radius x ^ 3 ∧
      Filter.Tendsto
        (PhyslibElectromagnetism.Curved.Copson.average M
          (GeneralRelativity.Metrics.Spherical.radius x) q M)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (PhyslibElectromagnetism.Curved.SelfForce.Static.measured M q K x τ))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.SelfForce.Static.Exterior M x`
- `hd : PhyslibElectromagnetism.Curved.SelfForce.Dominated K τ (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)`
- `hv : PhyslibElectromagnetism.Curved.Copson.Vacuum M w p u d`
- `hs : 2 * M < s`
- `hb : s < GeneralRelativity.Metrics.Spherical.radius x`
- `hc : PhyslibElectromagnetism.Curved.Copson.enclosed M (GeneralRelativity.Metrics.Spherical.radius x) 1 0 s - (∫ (y : ℝ) in -1..1, p s y) / 2 = 0`
- `hH : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy fun t y => w t y - a) (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)`
- `hfar : Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.discrepancy w) Filter.atTop (nhds 0)`
- `hχ : ContDiffAt ℝ 2 χ (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ)`
- `he : ∀ᶠ (y : SpaceTime) in nhds (PhyslibElectromagnetism.Curved.SelfForce.Static.line M x τ), z y ∈ Set.Icc (-1) 1 ∧ ∀ (j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.SelfForce.history K τ y j = (if j = Sum.inl 0 then -w (GeneralRelativity.Metrics.Spherical.radius y) (z y) else 0) + SpaceTime.deriv j χ y`
