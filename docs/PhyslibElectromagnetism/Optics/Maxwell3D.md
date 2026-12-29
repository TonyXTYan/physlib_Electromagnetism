# From three-dimensional Maxwell fields to a slab

Module `PhyslibElectromagnetism.Optics.Maxwell3D`, source [`PhyslibElectromagnetism/Optics/Maxwell3D.lean`](../../../PhyslibElectromagnetism/Optics/Maxwell3D.lean).

Use real instantaneous E (V/m) and H (A/m) in a source-free, homogeneous
isotropic medium of permittivity ε (F/m) and permeability μ (H/m). Coordinates
are in metres, time in seconds and angular frequency ω in rad/s. A phasor
A + i B represents the real part of (A + i B) exp(−iωt).

The normal is the third Cartesian basis vector. We assume translation symmetry
parallel to the faces and single-frequency time dependence. The spatial fields
are differentiable extensions of the interior up to the faces. These hypotheses
allow both transverse polarisations and arbitrary superpositions of forward
and backward waves. The curl equations alone suffice for the reduction.

Pointwise laws inside the slab do not constrain jumps between media. For those
we use the integral curl laws across shrinking rectangular loops, with no sheet
current. For example, the model covers normal incidence from a lossless medium
onto a dielectric film surrounded on both sides by that medium.

For a vacuum region the final section obtains the differential equations
from Physlib’s four-potential extremality condition. Free-space smoothness
and a material interface are separate hypotheses. We do not extend a single
smooth potential through a jump in the constitutive coefficients.

### `PhyslibElectromagnetism.Maxwell3D.laws`

Real fields obey both Gauss laws, Faraday and Ampère–Maxwell at x for
all times. Time derivatives below will be witnessed by the harmonic ansatz.

```lean
def PhyslibElectromagnetism.Maxwell3D.laws (ε μ : ℝ) (E H : ℝ → Space → EuclideanSpace ℝ (Fin 3))
  (x : Space) : Prop
```

Definition:

```lean
def laws (ε μ : ℝ) (E H : ℝ → Field) (x : Space 3) : Prop :=
  ∀ t : ℝ, (∇ ⬝ E t) x = 0 ∧ (∇ ⬝ H t) x = 0 ∧
    (∇ ⨯ E t) x = (-μ) • _root_.deriv (fun s => H s x) t ∧
    (∇ ⨯ H t) x = ε • _root_.deriv (fun s => E s x) t
```

### `PhyslibElectromagnetism.Maxwell3D.instant`

Instantaneous field from its two real quadratures.

```lean
def PhyslibElectromagnetism.Maxwell3D.instant (ω : ℝ) (A B : Space → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
  (x : Space) : EuclideanSpace ℝ (Fin 3)
```

Definition:

```lean
def instant (ω : ℝ) (A B : Field) (t : ℝ) (x : Space 3) : Vec :=
  Real.cos (ω * t) • A x + Real.sin (ω * t) • B x
```

### `PhyslibElectromagnetism.Maxwell3D.quadrature_curls`

Sample at zero and a quarter period to isolate the two quadratures of
each curl equation. This step uses neither a spatial ansatz nor polarisation.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.quadrature_curls {ε μ ω : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} {x : Space} (hω : ω ≠ 0)
  (h :
    PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
      (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x) :
  Space.curl A x = (-μ * ω) • D x ∧
    Space.curl B x = (μ * ω) • C x ∧
      Space.curl C x = (ε * ω) • B x ∧ Space.curl D x = -(ε * ω) • A x
```

Hypotheses:

- `hω : ω ≠ 0`
- `h : PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B) (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x`

### `PhyslibElectromagnetism.Maxwell3D.normal`

The normal line on which the fields are sampled.

```lean
def PhyslibElectromagnetism.Maxwell3D.normal (z : ℝ) : Space
```

Definition:

```lean
def normal (z : ℝ) : Space 3 := z • Space.basis 2
```

### `PhyslibElectromagnetism.Maxwell3D.planar`

Spatial regularity at x and invariance under both tangential translations.

```lean
def PhyslibElectromagnetism.Maxwell3D.planar (F : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : Prop
```

Definition:

```lean
def planar (F : Field) (x : Space 3) : Prop :=
  (∀ i : Fin 3, DifferentiableAt ℝ (fun y => F y i) x) ∧
  ∀ j : Fin 3, j ≠ 2 → ∀ s : ℝ, F (x + s • Space.basis j) = F x
```

### `PhyslibElectromagnetism.Maxwell3D.transverse`

No longitudinal field is possible for a nonzero frequency and nonzero
material coefficients. In particular, transversality need not be postulated.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.transverse {ε μ ω : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} {x : Space} (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
  (h :
    PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
      (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x)
  (a : PhyslibElectromagnetism.Maxwell3D.planar A x)
  (b : PhyslibElectromagnetism.Maxwell3D.planar B x)
  (c : PhyslibElectromagnetism.Maxwell3D.planar C x)
  (d : PhyslibElectromagnetism.Maxwell3D.planar D x) :
  (A x).ofLp 2 = 0 ∧ (B x).ofLp 2 = 0 ∧ (C x).ofLp 2 = 0 ∧ (D x).ofLp 2 = 0
```

Hypotheses:

- `hε : ε ≠ 0`
- `hμ : μ ≠ 0`
- `hω : ω ≠ 0`
- `h : PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B) (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x`
- `a : PhyslibElectromagnetism.Maxwell3D.planar A x`
- `b : PhyslibElectromagnetism.Maxwell3D.planar B x`
- `c : PhyslibElectromagnetism.Maxwell3D.planar C x`
- `d : PhyslibElectromagnetism.Maxwell3D.planar D x`

### `PhyslibElectromagnetism.Maxwell3D.phasor`

Peak phasor of a Cartesian component on the normal line.

```lean
def PhyslibElectromagnetism.Maxwell3D.phasor (A B : Space → EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
  (z : ℝ) : ℂ
```

Definition:

```lean
def phasor (A B : Field) (i : Fin 3) (z : ℝ) : ℂ :=
  (A (normal z) i : ℂ) + (B (normal z) i : ℂ) * Complex.I
```

### `PhyslibElectromagnetism.Maxwell3D.slab`

Three-dimensional hypotheses on the normal line, including at the
endpoints for the interior extensions of the quadratures.

```lean
def PhyslibElectromagnetism.Maxwell3D.slab (ε μ ω L : ℝ) (A B C D : Space → EuclideanSpace ℝ (Fin 3)) :
  Prop
```

Definition:

```lean
def slab (ε μ ω L : ℝ) (A B C D : Field) : Prop :=
  ∀ z ∈ Icc 0 L, laws ε μ (instant ω A B) (instant ω C D) (normal z) ∧
    planar A (normal z) ∧ planar B (normal z) ∧ planar C (normal z) ∧ planar D (normal z)
```

### `PhyslibElectromagnetism.Maxwell3D.slab_curls`

The real Maxwell equations imply the scalar complex slab system for
the Eₓ, Hᵧ polarisation.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.slab_curls {ε μ ω L : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0)
  (h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D) :
  PhyslibElectromagnetism.MaxwellSlab.curls (PhyslibElectromagnetism.Maxwell3D.phasor A B 0)
    (PhyslibElectromagnetism.Maxwell3D.phasor C D 1) ε μ ω L
```

Hypotheses:

- `hω : ω ≠ 0`
- `h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D`

### `PhyslibElectromagnetism.Maxwell3D.slab_curls_y`

The complementary polarisation uses the right-handed pair Eᵧ, −Hₓ.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.slab_curls_y {ε μ ω L : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0)
  (h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D) :
  PhyslibElectromagnetism.MaxwellSlab.curls (PhyslibElectromagnetism.Maxwell3D.phasor A B 1)
    (fun z => -PhyslibElectromagnetism.Maxwell3D.phasor C D 0 z) ε μ ω L
```

Hypotheses:

- `hω : ω ≠ 0`
- `h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D`

### `PhyslibElectromagnetism.Maxwell3D.loopLaw`

Integral curl law across a rectangular loop of half-height h, per metre
of width, in one tangential polarisation. F and G are the left and right
fields in the same Cartesian basis. K is the ordinary bulk contribution
to circulation per unit height and J the signed sheet contribution. The
normal edges cancel by tangential translation symmetry.

```lean
def PhyslibElectromagnetism.Maxwell3D.loopLaw (F G K : ℝ → ℂ) (z : ℝ) (J : ℂ) : Prop
```

Definition:

```lean
def loopLaw (F G K : ℝ → ℂ) (z : ℝ) (J : ℂ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), IntervalIntegrable K volume (z-h) (z+h) ∧
    G (z+h) - F (z-h) = J + ∫ s in (z-h)..(z+h), K s
```

### `PhyslibElectromagnetism.Maxwell3D.sheet_jump`

A locally integrable bulk source cannot contribute to the jump. This
works even for an unbounded bulk source or a step in a material coefficient.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.sheet_jump {F G K : ℝ → ℂ} {z : ℝ} {J : ℂ} (f : ContinuousAt F z)
  (g : ContinuousAt G z) (h : PhyslibElectromagnetism.Maxwell3D.loopLaw F G K z J) : G z - F z = J
```

Hypotheses:

- `f : ContinuousAt F z`
- `g : ContinuousAt G z`
- `h : PhyslibElectromagnetism.Maxwell3D.loopLaw F G K z J`

### `PhyslibElectromagnetism.Maxwell3D.interface`

Faraday and Ampère–Maxwell integral laws at the face z with the medium
(ε₁, μ₁) on the left, (ε₂, μ₂) on the right. The two integrands are iωBᵧ
and iωDₓ. Both sheet contributions vanish.

```lean
def PhyslibElectromagnetism.Maxwell3D.interface (ε₁ μ₁ ε₂ μ₂ ω z : ℝ) (E₁ H₁ E₂ H₂ : ℝ → ℂ) : Prop
```

Definition:

```lean
def interface (ε₁ μ₁ ε₂ μ₂ ω z : ℝ) (E₁ H₁ E₂ H₂ : ℝ → ℂ) : Prop :=
  loopLaw E₁ E₂ (fun s => I * ω *
    (if s ≤ z then μ₁ * H₁ s else μ₂ * H₂ s)) z 0 ∧
  loopLaw H₁ H₂ (fun s => I * ω *
    (if s ≤ z then ε₁ * E₁ s else ε₂ * E₂ s)) z 0
```

### `PhyslibElectromagnetism.Maxwell3D.matching`

With continuous extensions on each side, the two tangential traces
must match across a sheet-free interface.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.matching {ω ε₁ μ₁ ε₂ μ₂ z : ℝ} {E₁ H₁ E₂ H₂ : ℝ → ℂ}
  (h : PhyslibElectromagnetism.Maxwell3D.interface ε₁ μ₁ ε₂ μ₂ ω z E₁ H₁ E₂ H₂)
  (a : ContinuousAt E₁ z) (b : ContinuousAt H₁ z) (c : ContinuousAt E₂ z) (d : ContinuousAt H₂ z) :
  E₂ z = E₁ z ∧ H₂ z = H₁ z
```

Hypotheses:

- `h : PhyslibElectromagnetism.Maxwell3D.interface ε₁ μ₁ ε₂ μ₂ ω z E₁ H₁ E₂ H₂`
- `a : ContinuousAt E₁ z`
- `b : ContinuousAt H₁ z`
- `c : ContinuousAt E₂ z`
- `d : ContinuousAt H₂ z`

### `PhyslibElectromagnetism.Maxwell3D.reflection`

Airy reflection for a positive thickness, lossless film between equal
lossless exterior media. The exterior data are continuous extensions to
the respective faces with unit incoming characteristic amplitude on the
left and no incoming wave on the right. Thus Eₗ 0 − 1 is the reflected
electric amplitude. Neither interior propagation nor tangential matching
is assumed. The incident and reflected electric fields are both along x.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.reflection {ε μ ω L : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} {ε₀ μ₀ : ℝ} {Eₗ Hₗ Eᵣ Hᵣ : ℝ → ℂ} (hε : 0 < ε)
  (hμ : 0 < μ) (hω : ω ≠ 0) (hL : 0 < L) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀)
  (h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D)
  (hl :
    PhyslibElectromagnetism.Maxwell3D.interface ε₀ μ₀ ε μ ω 0 Eₗ Hₗ
      (PhyslibElectromagnetism.Maxwell3D.phasor A B 0)
      (PhyslibElectromagnetism.Maxwell3D.phasor C D 1))
  (hr :
    PhyslibElectromagnetism.Maxwell3D.interface ε μ ε₀ μ₀ ω L
      (PhyslibElectromagnetism.Maxwell3D.phasor A B 0)
      (PhyslibElectromagnetism.Maxwell3D.phasor C D 1) Eᵣ Hᵣ)
  (el : ContinuousAt Eₗ 0) (ml : ContinuousAt Hₗ 0) (er : ContinuousAt Eᵣ L)
  (mr : ContinuousAt Hᵣ L) (incident : Hₗ 0 + ↑√(ε₀ / μ₀) * Eₗ 0 = 2 * ↑√(ε₀ / μ₀))
  (outgoing : Hᵣ L - ↑√(ε₀ / μ₀) * Eᵣ L = 0) :
  have y := √(ε₀ / μ₀);
  have Y := √(ε / μ);
  have a := ↑((y - Y) / (y + Y));
  have p := Complex.exp (Complex.I * ↑ω * ↑μ * ↑Y * ↑L);
  Eₗ 0 - 1 = (a - a * p ^ 2) / (1 - a * a * p ^ 2)
```

Hypotheses:

- `hε : 0 < ε`
- `hμ : 0 < μ`
- `hω : ω ≠ 0`
- `hL : 0 < L`
- `hε₀ : 0 < ε₀`
- `hμ₀ : 0 < μ₀`
- `h : PhyslibElectromagnetism.Maxwell3D.slab ε μ ω L A B C D`
- `hl : PhyslibElectromagnetism.Maxwell3D.interface ε₀ μ₀ ε μ ω 0 Eₗ Hₗ (PhyslibElectromagnetism.Maxwell3D.phasor A B 0) (PhyslibElectromagnetism.Maxwell3D.phasor C D 1)`
- `hr : PhyslibElectromagnetism.Maxwell3D.interface ε μ ε₀ μ₀ ω L (PhyslibElectromagnetism.Maxwell3D.phasor A B 0) (PhyslibElectromagnetism.Maxwell3D.phasor C D 1) Eᵣ Hᵣ`
- `el : ContinuousAt Eₗ 0`
- `ml : ContinuousAt Hₗ 0`
- `er : ContinuousAt Eᵣ L`
- `mr : ContinuousAt Hᵣ L`
- `incident : Hₗ 0 + ↑√(ε₀ / μ₀) * Eₗ 0 = 2 * ↑√(ε₀ / μ₀)`
- `outgoing : Hᵣ L - ↑√(ε₀ / μ₀) * Eᵣ L = 0`

### `PhyslibElectromagnetism.Maxwell3D.sourced`

Maxwell equations with volume sources ρ (C/m³) and J (A/m²), including
witnesses to differentiability in time. This formulation allows a later
specialisation to a region without sources.

```lean
def PhyslibElectromagnetism.Maxwell3D.sourced (ε μ : ℝ) (E H : ℝ → Space → EuclideanSpace ℝ (Fin 3))
  (ρ : ℝ → Space → ℝ) (J : ℝ → Space → EuclideanSpace ℝ (Fin 3)) (x : Space) : Prop
```

Definition:

```lean
def sourced (ε μ : ℝ) (E H : ℝ → Field) (ρ : ℝ → Space 3 → ℝ)
    (J : ℝ → Field) (x : Space 3) : Prop :=
  ∀ t : ℝ, ∃ Et Ht : Vec, HasDerivAt (fun s => E s x) Et t ∧
    HasDerivAt (fun s => H s x) Ht t ∧
    (∇ ⬝ E t) x = ρ t x / ε ∧ (∇ ⬝ H t) x = 0 ∧
    (∇ ⨯ E t) x = (-μ) • Ht ∧ (∇ ⨯ H t) x = J t x + ε • Et
```

### `PhyslibElectromagnetism.Maxwell3D.sourced.to_laws`

In a region without charge or current the sourced equations give the
four equations used by the optical reduction.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.sourced.to_laws {ε μ : ℝ} {x : Space}
  {E H J : ℝ → Space → EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → Space → ℝ}
  (h : PhyslibElectromagnetism.Maxwell3D.sourced ε μ E H ρ J x) (hρ : ∀ (t : ℝ), ρ t x = 0)
  (hJ : ∀ (t : ℝ), J t x = 0) : PhyslibElectromagnetism.Maxwell3D.laws ε μ E H x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Maxwell3D.sourced ε μ E H ρ J x`
- `hρ : ∀ (t : ℝ), ρ t x = 0`
- `hJ : ∀ (t : ℝ), J t x = 0`

### `PhyslibElectromagnetism.Maxwell3D.sourced.energy`

A sourced Maxwell solution obeys the local energy law when the two
spatial slices are differentiable. Positive E · J in W/m³ transfers power
from the field to matter.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.sourced.energy {ε μ : ℝ} {x : Space}
  {E H J : ℝ → Space → EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → Space → ℝ}
  (h : PhyslibElectromagnetism.Maxwell3D.sourced ε μ E H ρ J x) (t : ℝ)
  (hE : Differentiable ℝ (E t)) (hH : Differentiable ℝ (H t)) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Poynting.density ε μ (E s x) (H s x))
    (-Space.div
          (fun y =>
            (fun a b =>
                (WithLp.equiv 2 (Fin 3 → ℝ)).symm
                  ((crossProduct ((WithLp.equiv 2 (Fin 3 → ℝ)) a))
                    ((WithLp.equiv 2 (Fin 3 → ℝ)) b)))
              (E t y) (H t y))
          x -
      inner ℝ (E t x) (J t x))
    t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Maxwell3D.sourced ε μ E H ρ J x`
- `hE : Differentiable ℝ (E t)`
- `hH : Differentiable ℝ (H t)`

### `PhyslibElectromagnetism.Maxwell3D.sourced_of_extremum`

In free space the equations with sources follow from Physlib's smooth
four-potential extremality condition. We identify time in seconds via
`Time.toRealCLE` and take H = B / μ₀. No assertion about the response of a
material to the field is needed for this vacuum result.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.sourced_of_extremum {𝓕 : Electromagnetism.FreeSpace}
  (V : Electromagnetism.ElectromagneticPotential) (J : Electromagnetism.LorentzCurrentDensity)
  (h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J) (hV : ContDiff ℝ (↑⊤) (V.val 3))
  (hJ : ContDiff ℝ (↑⊤) J) (x : Space) :
  PhyslibElectromagnetism.Maxwell3D.sourced 𝓕.ε₀ 𝓕.μ₀
    (fun t => Electromagnetism.ElectromagneticPotential.electricField 𝓕.c V (Time.toRealCLE.symm t))
    (fun t =>
      𝓕.μ₀⁻¹ •
        Electromagnetism.ElectromagneticPotential.magneticField 𝓕.c V (Time.toRealCLE.symm t))
    (fun t => Electromagnetism.LorentzCurrentDensity.chargeDensity 𝓕.c J (Time.toRealCLE.symm t))
    (fun t => Electromagnetism.LorentzCurrentDensity.currentDensity 𝓕.c J (Time.toRealCLE.symm t)) x
```

Hypotheses:

- `h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J`
- `hV : ContDiff ℝ (↑⊤) (V.val 3)`
- `hJ : ContDiff ℝ (↑⊤) J`

### `PhyslibElectromagnetism.Maxwell3D.slab_of_extremum`

A smooth vacuum extremum with planar harmonic fields and vanishing
sources on the normal line supplies all the hypotheses of the slab
reduction. The two time-dependent equalities specify the frequency and
the four quadratures, without prescribing any normal dependence.

```lean
theorem PhyslibElectromagnetism.Maxwell3D.slab_of_extremum {L : ℝ}
  {A B C D : Space → EuclideanSpace ℝ (Fin 3)} {ν : ℝ} {𝓕 : Electromagnetism.FreeSpace}
  (V : Electromagnetism.ElectromagneticPotential) (J : Electromagnetism.LorentzCurrentDensity)
  (h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J) (hV : ContDiff ℝ (↑⊤) (V.val 3))
  (hJ : ContDiff ℝ (↑⊤) J) (hν : ν ≠ 0)
  (hf :
    ∀ (t : Time),
      ∀ z ∈ Set.Icc 0 L,
        Electromagnetism.LorentzCurrentDensity.chargeDensity 𝓕.c J t
              (PhyslibElectromagnetism.Maxwell3D.normal z) =
            0 ∧
          Electromagnetism.LorentzCurrentDensity.currentDensity 𝓕.c J t
              (PhyslibElectromagnetism.Maxwell3D.normal z) =
            0)
  (he :
    (fun t =>
        Electromagnetism.ElectromagneticPotential.electricField 𝓕.c V (Time.toRealCLE.symm t)) =
      PhyslibElectromagnetism.Maxwell3D.instant ν A B)
  (hm :
    (fun t =>
        𝓕.μ₀⁻¹ •
          Electromagnetism.ElectromagneticPotential.magneticField 𝓕.c V (Time.toRealCLE.symm t)) =
      PhyslibElectromagnetism.Maxwell3D.instant ν C D)
  (hs :
    ∀ F ∈ {A, B, C, D},
      ∀ (x : Space) (j : Fin 3), j ≠ 2 → ∀ (s : ℝ), F (x + s • Space.basis j) = F x) :
  PhyslibElectromagnetism.Maxwell3D.slab 𝓕.ε₀ 𝓕.μ₀ ν L A B C D
```

Hypotheses:

- `h : Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕 V J`
- `hV : ContDiff ℝ (↑⊤) (V.val 3)`
- `hJ : ContDiff ℝ (↑⊤) J`
- `hν : ν ≠ 0`
- `hf : ∀ (t : Time), ∀ z ∈ Set.Icc 0 L, Electromagnetism.LorentzCurrentDensity.chargeDensity 𝓕.c J t (PhyslibElectromagnetism.Maxwell3D.normal z) = 0 ∧ Electromagnetism.LorentzCurrentDensity.currentDensity 𝓕.c J t (PhyslibElectromagnetism.Maxwell3D.normal z) = 0`
- `he : (fun t => Electromagnetism.ElectromagneticPotential.electricField 𝓕.c V (Time.toRealCLE.symm t)) = PhyslibElectromagnetism.Maxwell3D.instant ν A B`
- `hm : (fun t => 𝓕.μ₀⁻¹ • Electromagnetism.ElectromagneticPotential.magneticField 𝓕.c V (Time.toRealCLE.symm t)) = PhyslibElectromagnetism.Maxwell3D.instant ν C D`
- `hs : ∀ F ∈ {A, B, C, D}, ∀ (x : Space) (j : Fin 3), j ≠ 2 → ∀ (s : ℝ), F (x + s • Space.basis j) = F x`
