# Azimuthal current and the moving axial dipole

Module `PhyslibElectromagnetism.Curved.MovingAxial`, source [`PhyslibElectromagnetism/Curved/MovingAxial.lean`](../../../PhyslibElectromagnetism/Curved/MovingAxial.lean).

Use the point-current convention q dyⁱ/dσ per parameter interval
(with contravariant velocity) and the action convention
∂ᵢ(√−g Fⁱʲ) = −4π√−g Jʲ. Pairing the azimuthal current against an
axisymmetric test covector φ(u,v) U₁(θ) dφ gives the weight of the
axial dipole. Here U₁ = sin² θ. Both emission and measurement carry
the charge q.

For this one sector we form the retarded field on an observation
time slice and compute the radial Lorentz component after removing
the direct radial wavefront. Spatial components of dA use only the
restriction of A to that slice. The other harmonics and a spacetime
singular-field subtraction would be needed for the full force.

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipole_norm`

Angular coefficient of a unit axial dipole in the weak Maxwell
pairing, before integrating over azimuth.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipole_norm :
  ∫ (θ : ℝ) in 0..Real.pi,
      PhyslibElectromagnetism.Curved.Angular.profile 1 θ *
        PhyslibElectromagnetism.Curved.Angular.factor 1 θ =
    4 / 3
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipoleLoad`

Projection of the contravariant azimuthal current of a particle
of charge q, polar angle θ and angular rate ω.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipoleLoad (q θ ω : ℝ) : ℝ
```

Definition:

```lean
def dipoleLoad (q θ ω : ℝ) := 3/2 * q * ω * profile 1 θ
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.projected_source`

With the azimuthal integral 2π, the polar test norm and the
null-coordinate Jacobian, this radial impulse gives precisely the
point-current evaluation −4π q ω U₁(θ) φ(0,0).

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.projected_source {M : ℝ} (hM : 0 < M)
  (a q θ ω : ℝ) {L N U W : ℝ} (hL : L < 0) (hN : N < 0) (hU : 0 < U) (hW : 0 < W)
  {φ φu φuv : ℝ × ℝ → ℝ} (ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv) :
  (-(2 * Real.pi) * PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipoleLoad q θ ω *
        ∫ (t : ℝ) in 0..Real.pi,
          PhyslibElectromagnetism.Curved.Angular.profile 1 t *
            PhyslibElectromagnetism.Curved.Angular.factor 1 t) *
      ∫ (u : ℝ) in L..U,
        ∫ (v : ℝ) in N..W,
          PhyslibElectromagnetism.Curved.NullGreen.green
                (PhyslibElectromagnetism.Curved.NullGreen.barrier M 1) a u v *
              (4 * φuv (u, v) +
                PhyslibElectromagnetism.Curved.NullGreen.barrier M 1 (a + (v - u) / 2) * φ (u, v)) /
            2 =
    -(4 * Real.pi) * q * ω * PhyslibElectromagnetism.Curved.Angular.profile 1 θ * φ (0, 0)
```

Hypotheses:

- `hM : 0 < M`
- `hL : L < 0`
- `hN : N < 0`
- `hU : 0 < U`
- `hW : 0 < W`
- `ht : PhyslibElectromagnetism.Curved.NullGreen.Test U W φ φu φuv`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.centred`

Observation event in the null chart centred at the source event s,
at fixed time t(τ), with areal radius and angular coordinates from x.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.centred (A B : ℝ ≃o ℝ) (M τ s : ℝ)
  (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def centred (A B : ℝ ≃o ℝ) (M τ s : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  let δ := phase M 1 (x R) - position A B τ
  ⟨fun k => if k = Sum.inl 0 then A τ-δ-A s
    else if k = R then B τ+δ-B s else x k⟩
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.slice`

Axial covector on the time slice through τ. Use k = 0 for the
retarded signal and k = 1 to remove its direct Heaviside term.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.slice (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (M τ L k : ℝ)
  (x : SpaceTime) (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def slice (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (M τ L k : ℝ) (x : SpaceTime 3) (j : Idx) :=
  if j = F then signal A B m (barrier M 1) τ k L
    (phase M 1 (x R) - position A B τ) * profile 1 (x P) else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.superpose`

The full slice before subtraction is a superposition of the same
causal chart potentials verified in the vacuum Maxwell equations.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.superpose (A B : ℝ ≃o ℝ) (m : ℝ → ℝ) (M τ L : ℝ)
  (x : SpaceTime) (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.NullGreen.Worldline.slice A B m M τ L 0 x j =
    ∫ (s : ℝ) in L..τ,
      m s *
        PhyslibElectromagnetism.Curved.NullGreen.Chart.retarded M
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B s) 1
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.centred A B M τ s x) j
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.current`

The weight along a particle trajectory. Here ω = dφ/dσ is taken
with respect to the same parameter as the null clocks.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.current (q : ℝ) (θ ω : ℝ → ℝ) (s : ℝ) : ℝ
```

Definition:

```lean
def current (q : ℝ) (θ ω : ℝ → ℝ) (s : ℝ) := dipoleLoad q (θ s) (ω s)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipole_force`

Radial covector component of q Fᵢⱼ uʲ from the regular axial
dipole at the particle, for a finite segment with timelike radial
projection. Only the measured azimuthal velocity contributes.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.dipole_force {A B : ℝ ≃o ℝ} {M L τ i j : ℝ}
  {x : SpaceTime} (hM : 0 < M) (hL : L < τ) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ)
  (hi : 0 < i) (hj : 0 < j) (q : ℝ) {θ ω : ℝ → ℝ} (hθ : Continuous θ) (hω : Continuous ω)
  (hr : x.val 3 (Sum.inr 0) = PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ)
  (hp : x.val 3 (Sum.inr 1) = θ τ) (u : PhyslibElectromagnetism.Curved.Form)
  (hu : u (Sum.inr 2) = ω τ) :
  q *
      PhyslibElectromagnetism.Curved.Charged.contract u
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.slice A B
            (PhyslibElectromagnetism.Curved.NullGreen.Worldline.current q θ ω) M τ L 1)
          x (Sum.inr 0)) =
    q * ω τ * Real.sin (θ τ) ^ 2 *
        PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.current q θ ω)
          (PhyslibElectromagnetism.Curved.NullGreen.barrier M 1) τ L /
      (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn
        (PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ)
```

Hypotheses:

- `hM : 0 < M`
- `hL : L < τ`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hj : 0 < j`
- `hθ : Continuous θ`
- `hω : Continuous ω`
- `hr : x.val 3 (Sum.inr 0) = PhyslibElectromagnetism.Curved.NullGreen.Worldline.radiusAt A B M τ`
- `hp : x.val 3 (Sum.inr 1) = θ τ`
- `hu : u (Sum.inr 2) = ω τ`
