# A nonzero history contribution at a moving particle

Module `PhyslibElectromagnetism.Curved.MovingTail`, source [`PhyslibElectromagnetism/Curved/MovingTail.lean`](../../../PhyslibElectromagnetism/Curved/MovingTail.lean).

Work with finite source segments in one radiative multipole. The
radial derivative of the interior response vanishes at coincidence,
but its first coefficient in the source parameter separation is
proportional to the tortoise velocity times the barrier. This gives
a strict sign for short histories without estimating all earlier
interactions or assuming a value for the field on the worldline.

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.coincidence`

First nonzero coefficient of the moving radial history integrand.
It is proportional to the tortoise speed (j−i)/2.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.coincidence {A B : ℝ ≃o ℝ} {C τ i j : ℝ}
  {V m : ℝ → ℝ} (hv : Continuous V) (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C)
  (hm : Continuous m) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ) :
  Filter.Tendsto
    (fun s =>
      PhyslibElectromagnetism.Curved.NullGreen.Worldline.gradient A B m V τ (0, s) / (τ - s))
    (nhdsWithin τ (Set.Iio τ))
    (nhds
      (m τ * (j - i) * V (PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B τ) / 8))
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hm : Continuous m`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.short_history`

Strictly outward tortoise motion and positive source density
produce a positive direct-subtracted radial derivative for every
sufficiently short history in each Schwarzschild radiative degree.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.short_history {A B : ℝ ≃o ℝ} {M τ i j : ℝ}
  {m : ℝ → ℝ} {l : ℕ} (hM : 0 < M) (hl : 0 < l) (hm : Continuous m) (hp : 0 < m τ)
  (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ) (hv : i < j) :
  ∃ s < τ,
    ∀ L ∈ Set.Ioo s τ,
      0 <
        PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B m
          (PhyslibElectromagnetism.Curved.NullGreen.barrier M l) τ L
```

Hypotheses:

- `hM : 0 < M`
- `hl : 0 < l`
- `hm : Continuous m`
- `hp : 0 < m τ`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hv : i < j`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.outward_dipole`

The axial dipole contribution to the measured radial covector
is strictly positive on sufficiently short segments for positive
charge, positive angular rate and positive radial tortoise speed,
away from the polar axes. This is a sector sign, before adding other
modes or accounting for a pre-existing field.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.outward_dipole {A B : ℝ ≃o ℝ} {M τ i j : ℝ}
  (hM : 0 < M) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ) (hi : 0 < i) (hv : i < j)
  {q : ℝ} (hq : 0 < q) {θ ω : ℝ → ℝ} (hθ : Continuous θ) (hω : Continuous ω) (ho : 0 < ω τ)
  (hs : 0 < Real.sin (θ τ)) {x : SpaceTime}
  (hr : x.val 3 (Sum.inr 0) = PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ)
  (hp : x.val 3 (Sum.inr 1) = θ τ) (u : PhyslibElectromagnetism.Curved.Form)
  (hu : u (Sum.inr 2) = ω τ) :
  ∃ s < τ,
    ∀ L ∈ Set.Ioo s τ,
      0 <
        q *
          PhyslibElectromagnetism.Curved.Charged.contract u
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.NullGreen.Worldline.slice A B
                (PhyslibElectromagnetism.Curved.NullGreen.Worldline.current q θ ω) M τ L 1)
              x (Sum.inr 0))
```

Hypotheses:

- `hM : 0 < M`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hv : i < j`
- `hq : 0 < q`
- `hθ : Continuous θ`
- `hω : Continuous ω`
- `ho : 0 < ω τ`
- `hs : 0 < Real.sin (θ τ)`
- `hr : x.val 3 (Sum.inr 0) = PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ`
- `hp : x.val 3 (Sum.inr 1) = θ τ`
- `hu : u (Sum.inr 2) = ω τ`
