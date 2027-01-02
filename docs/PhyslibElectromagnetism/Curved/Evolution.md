# Maxwell evolution on spatial slices

Module `PhyslibElectromagnetism.Curved.Evolution`, source [`PhyslibElectromagnetism/Curved/Evolution.lean`](../../../PhyslibElectromagnetism/Curved/Evolution.lean).

Choose an oriented chart (t,x¹,x²,x³), signature (−,+,+,+), G = c = 1 and
Gaussian charge. Here B and D are coordinate flux densities and E and H
are spatial covectors. No orthonormal frame, zero shift or static metric is
assumed. The operator `curl3` uses the alternating symbol, with all volume
factors absorbed into the fields and sources. In particular, on a changing
metric it is the density D whose coordinate time derivative occurs in Ampère's
law. For example, in Cartesian Minkowski coordinates the densities reduce to
the usual B and E.

The local calculus comes from PhyslibAlpha. We work on a regular chart and
use only local smoothness so coordinate singularities elsewhere do not enter.
No shock or sheet source is included.

### `PhyslibElectromagnetism.Curved.Slice.time`

Time coordinate index.

```lean
abbrev PhyslibElectromagnetism.Curved.Slice.time : PhyslibElectromagnetism.Curved.Idx
```

Definition:

```lean
abbrev time : Idx := Sum.inl 0
```

### `PhyslibElectromagnetism.Curved.Slice.space`

Spatial coordinate index.

```lean
abbrev PhyslibElectromagnetism.Curved.Slice.space (i : Fin 3) : PhyslibElectromagnetism.Curved.Idx
```

Definition:

```lean
abbrev space (i : Fin 3) : Idx := Sum.inr i
```

### `PhyslibElectromagnetism.Curved.Slice.Triple`

Three coordinate components as functions on spacetime.

```lean
abbrev PhyslibElectromagnetism.Curved.Slice.Triple : Type
```

Definition:

```lean
abbrev Triple := Fin 3 → SpaceTime 3 → ℝ
```

### `PhyslibElectromagnetism.Curved.Slice.electric`

Electric covector Eᵢ = Fᵢ₀.

```lean
def PhyslibElectromagnetism.Curved.Slice.electric
  (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Slice.Triple
```

Definition:

```lean
def electric (F : SpaceTime 3 → Tensor) : Triple := fun i x => F x (space i) time
```

### `PhyslibElectromagnetism.Curved.Slice.axial`

Flux of the two-form through a positively oriented coordinate face.
Applied to F this is B, and applied to √(−g) F raised it is H.

```lean
def PhyslibElectromagnetism.Curved.Slice.axial (F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Slice.Triple
```

Definition:

```lean
def axial (F : SpaceTime 3 → Tensor) : Triple :=
  fun i x => F x (space (i+1)) (space (i+2))
```

### `PhyslibElectromagnetism.Curved.Slice.displacement`

Electric displacement density Dⁱ = √(−g) F⁰ⁱ for G = √(−g) F raised.

```lean
def PhyslibElectromagnetism.Curved.Slice.displacement
  (G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Slice.Triple
```

Definition:

```lean
def displacement (G : SpaceTime 3 → Tensor) : Triple := fun i x => G x time (space i)
```

### `PhyslibElectromagnetism.Curved.Slice.div3`

Coordinate divergence of a vector density.

```lean
def PhyslibElectromagnetism.Curved.Slice.div3 (V : PhyslibElectromagnetism.Curved.Slice.Triple)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def div3 (V : Triple) (x : SpaceTime 3) : ℝ := ∑ i, ∂_ (space i) (V i) x
```

### `PhyslibElectromagnetism.Curved.Slice.curl3`

Coordinate curl of a spatial covector.

```lean
def PhyslibElectromagnetism.Curved.Slice.curl3 (V : PhyslibElectromagnetism.Curved.Slice.Triple) :
  PhyslibElectromagnetism.Curved.Slice.Triple
```

Definition:

```lean
def curl3 (V : Triple) : Triple :=
  fun i x => ∂_ (space (i+1)) (V (i+2)) x - ∂_ (space (i+2)) (V (i+1)) x
```

### `PhyslibElectromagnetism.Curved.Slice.source`

Four-current density including the Gaussian factor 4π.

```lean
def PhyslibElectromagnetism.Curved.Slice.source (w : SpaceTime → ℝ)
  (J : SpaceTime → PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def source (w : SpaceTime 3 → ℝ) (J : SpaceTime 3 → Form) (i : Idx) (x : SpaceTime 3) : ℝ :=
  4 * Real.pi * w x * J x i
```

### `PhyslibElectromagnetism.Curved.Slice.magnetic_gauss`

The purely spatial component of dF = 0 is magnetic Gauss.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.magnetic_gauss
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (h : PhyslibElectromagnetism.Curved.closed F x) :
  PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.axial F) x = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.closed F x`

### `PhyslibElectromagnetism.Curved.Slice.faraday`

The components with one time index give Faraday's evolution law.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.faraday {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (h : PhyslibElectromagnetism.Curved.closed F x) (i : Fin 3) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
      (PhyslibElectromagnetism.Curved.Slice.axial F i) x =
    -PhyslibElectromagnetism.Curved.Slice.curl3 (PhyslibElectromagnetism.Curved.Slice.electric F) i
        x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`
- `h : PhyslibElectromagnetism.Curved.closed F x`

### `PhyslibElectromagnetism.Curved.Slice.time_component`

The temporal divergence component is minus the divergence of D.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.time_component
  {G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i) :
  PhyslibElectromagnetism.Curved.divergence G x PhyslibElectromagnetism.Curved.Slice.time =
    -PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.displacement G)
        x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i`

### `PhyslibElectromagnetism.Curved.Slice.space_component`

Spatial divergence components split into ∂ₜD − curl H.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.space_component
  {G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime}
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i)
  (i : Fin 3) :
  PhyslibElectromagnetism.Curved.divergence G x (PhyslibElectromagnetism.Curved.Slice.space i) =
    SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
        (PhyslibElectromagnetism.Curved.Slice.displacement G i) x -
      PhyslibElectromagnetism.Curved.Slice.curl3 (PhyslibElectromagnetism.Curved.Slice.axial G) i x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), G y i j = -G y j i`

### `PhyslibElectromagnetism.Curved.Slice.split_maxwell`

Both constraints and both evolution laws follow from spacetime Maxwell
equations. The inverse metric gi and volume density w enter only through
G = √(−g) F raised and the densitised charge and current.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.split_maxwell
  {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (w : SpaceTime → ℝ)
  (gi : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (J : SpaceTime → PhyslibElectromagnetism.Curved.Form)
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (h : PhyslibElectromagnetism.Curved.closed F x)
  (ha :
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux w gi F) x j =
        -(4 * Real.pi) * w x * J x j) :
  have G := PhyslibElectromagnetism.Curved.flux w gi F;
  PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.axial F) x = 0 ∧
    PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.displacement G)
          x =
        PhyslibElectromagnetism.Curved.Slice.source w J PhyslibElectromagnetism.Curved.Slice.time
          x ∧
      (∀ (i : Fin 3),
          SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
              (PhyslibElectromagnetism.Curved.Slice.axial F i) x =
            -PhyslibElectromagnetism.Curved.Slice.curl3
                (PhyslibElectromagnetism.Curved.Slice.electric F) i x) ∧
        ∀ (i : Fin 3),
          SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
              (PhyslibElectromagnetism.Curved.Slice.displacement G i) x =
            PhyslibElectromagnetism.Curved.Slice.curl3
                (PhyslibElectromagnetism.Curved.Slice.axial G) i x -
              PhyslibElectromagnetism.Curved.Slice.source w J
                (PhyslibElectromagnetism.Curved.Slice.space i) x
```

Hypotheses:

- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`
- `h : PhyslibElectromagnetism.Curved.closed F x`
- `ha : ∀ (j : PhyslibElectromagnetism.Curved.Idx), PhyslibElectromagnetism.Curved.divergence (PhyslibElectromagnetism.Curved.flux w gi F) x j = -(4 * Real.pi) * w x * J x j`

### `PhyslibElectromagnetism.Curved.Slice.split_of_action`

All four equations from stationarity of the covariant action and a
locally C² potential. The magnetic constraint and Faraday update follow
from d²A = 0. No Maxwell equation is required as input.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.split_of_action {x : SpaceTime} {U : Set SpaceTime}
  {w : SpaceTime → ℝ} {gi : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A J : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (hr :
    PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (hs : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (hx : x ∈ U)
  (ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x) :
  have F := PhyslibElectromagnetism.Curved.field A;
  have G := PhyslibElectromagnetism.Curved.flux w gi F;
  PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.axial F) x = 0 ∧
    PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.displacement G)
          x =
        PhyslibElectromagnetism.Curved.Slice.source w J PhyslibElectromagnetism.Curved.Slice.time
          x ∧
      (∀ (i : Fin 3),
          SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
              (PhyslibElectromagnetism.Curved.Slice.axial F i) x =
            -PhyslibElectromagnetism.Curved.Slice.curl3
                (PhyslibElectromagnetism.Curved.Slice.electric F) i x) ∧
        ∀ (i : Fin 3),
          SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
              (PhyslibElectromagnetism.Curved.Slice.displacement G i) x =
            PhyslibElectromagnetism.Curved.Slice.curl3
                (PhyslibElectromagnetism.Curved.Slice.axial G) i x -
              PhyslibElectromagnetism.Curved.Slice.source w J
                (PhyslibElectromagnetism.Curved.Slice.space i) x
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `hs : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `ha : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`

### `PhyslibElectromagnetism.Curved.Slice.regular`

A twice continuously differentiable spatial triple near the event.

```lean
def PhyslibElectromagnetism.Curved.Slice.regular (U : PhyslibElectromagnetism.Curved.Slice.Triple)
  (x : SpaceTime) : Prop
```

Definition:

```lean
def regular (U : Triple) (x : SpaceTime 3) : Prop :=
  ∀ i, ContDiffAt ℝ 2 (U i) x
```

### `PhyslibElectromagnetism.Curved.Slice.div_curl`

Mixed derivatives cancel in the coordinate density formulation.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.div_curl {x : SpaceTime}
  {E : PhyslibElectromagnetism.Curved.Slice.Triple}
  (h : PhyslibElectromagnetism.Curved.Slice.regular E x) :
  PhyslibElectromagnetism.Curved.Slice.div3 (PhyslibElectromagnetism.Curved.Slice.curl3 E) x = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Slice.regular E x`

### `PhyslibElectromagnetism.Curved.Slice.magnetic_rate`

A neighbourhood of the Faraday update alone suffices to preserve
the magnetic Gauss residual to first order, even if it is nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.magnetic_rate {x : SpaceTime}
  {B E : PhyslibElectromagnetism.Curved.Slice.Triple}
  (hb : PhyslibElectromagnetism.Curved.Slice.regular B x)
  (he : PhyslibElectromagnetism.Curved.Slice.regular E x)
  (hf :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∀ (i : Fin 3),
        SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (B i) y =
          -PhyslibElectromagnetism.Curved.Slice.curl3 E i y) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
      (PhyslibElectromagnetism.Curved.Slice.div3 B) x =
    0
```

Hypotheses:

- `hb : PhyslibElectromagnetism.Curved.Slice.regular B x`
- `he : PhyslibElectromagnetism.Curved.Slice.regular E x`
- `hf : ∀ᶠ (y : SpaceTime) in nhds x, ∀ (i : Fin 3), SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (B i) y = -PhyslibElectromagnetism.Curved.Slice.curl3 E i y`

### `PhyslibElectromagnetism.Curved.Slice.electric_rate`

The electric Gauss residual has rate minus the continuity residual.
The source terms ρ and J both contain 4π√(−g).

```lean
theorem PhyslibElectromagnetism.Curved.Slice.electric_rate {x : SpaceTime}
  {D H J : PhyslibElectromagnetism.Curved.Slice.Triple} {ρ : SpaceTime → ℝ}
  (hd : PhyslibElectromagnetism.Curved.Slice.regular D x)
  (hh : PhyslibElectromagnetism.Curved.Slice.regular H x) (hq : DifferentiableAt ℝ ρ x)
  (hj : ∀ (i : Fin 3), DifferentiableAt ℝ (J i) x)
  (ha :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∀ (i : Fin 3),
        SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y =
          PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time
      (fun y => PhyslibElectromagnetism.Curved.Slice.div3 D y - ρ y) x =
    -(SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time ρ x +
        PhyslibElectromagnetism.Curved.Slice.div3 J x)
```

Hypotheses:

- `hd : PhyslibElectromagnetism.Curved.Slice.regular D x`
- `hh : PhyslibElectromagnetism.Curved.Slice.regular H x`
- `hq : DifferentiableAt ℝ ρ x`
- `hj : ∀ (i : Fin 3), DifferentiableAt ℝ (J i) x`
- `ha : ∀ᶠ (y : SpaceTime) in nhds x, ∀ (i : Fin 3), SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y = PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y`

### `PhyslibElectromagnetism.Curved.Slice.continuity`

Conversely, imposing both electric equations throughout a neighbourhood
forces continuity of the densitised charge and current there.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.continuity {x : SpaceTime}
  {D H J : PhyslibElectromagnetism.Curved.Slice.Triple} {ρ : SpaceTime → ℝ}
  (hd : PhyslibElectromagnetism.Curved.Slice.regular D x)
  (hh : PhyslibElectromagnetism.Curved.Slice.regular H x) (hq : DifferentiableAt ℝ ρ x)
  (hj : ∀ (i : Fin 3), DifferentiableAt ℝ (J i) x)
  (hg : ∀ᶠ (y : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Slice.div3 D y = ρ y)
  (ha :
    ∀ᶠ (y : SpaceTime) in nhds x,
      ∀ (i : Fin 3),
        SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y =
          PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y) :
  SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time ρ x +
      PhyslibElectromagnetism.Curved.Slice.div3 J x =
    0
```

Hypotheses:

- `hd : PhyslibElectromagnetism.Curved.Slice.regular D x`
- `hh : PhyslibElectromagnetism.Curved.Slice.regular H x`
- `hq : DifferentiableAt ℝ ρ x`
- `hj : ∀ (i : Fin 3), DifferentiableAt ℝ (J i) x`
- `hg : ∀ᶠ (y : SpaceTime) in nhds x, PhyslibElectromagnetism.Curved.Slice.div3 D y = ρ y`
- `ha : ∀ᶠ (y : SpaceTime) in nhds x, ∀ (i : Fin 3), SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y = PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y`

### `PhyslibElectromagnetism.Curved.Slice.advance`

Advance coordinate time by t at fixed spatial coordinates. This need
not be a physical observer's trajectory.

```lean
def PhyslibElectromagnetism.Curved.Slice.advance (x : SpaceTime) (t : ℝ) : SpaceTime
```

Definition:

```lean
def advance (x : SpaceTime 3) (t : ℝ) : SpaceTime 3 :=
  x + t • Lorentz.Vector.basis time
```

### `PhyslibElectromagnetism.Curved.Slice.propagate`

The evolution equations and densitised current continuity propagate
both Gauss constraints for finite coordinate time. In fact, both initial
residuals, including nonzero errors, persist unchanged. The equations
must hold on neighbourhoods of the time segment so their spatial
derivatives can be taken.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.propagate {x : SpaceTime}
  {B E D H J : PhyslibElectromagnetism.Curved.Slice.Triple} {ρ : SpaceTime → ℝ} {T : ℝ} (ht : 0 ≤ T)
  (h :
    ∀ t ∈ Set.Icc 0 T,
      have p := PhyslibElectromagnetism.Curved.Slice.advance x t;
      PhyslibElectromagnetism.Curved.Slice.regular B p ∧
        PhyslibElectromagnetism.Curved.Slice.regular E p ∧
          PhyslibElectromagnetism.Curved.Slice.regular D p ∧
            PhyslibElectromagnetism.Curved.Slice.regular H p ∧
              DifferentiableAt ℝ ρ p ∧
                (∀ (i : Fin 3), DifferentiableAt ℝ (J i) p) ∧
                  (∀ᶠ (y : SpaceTime) in nhds p,
                      ∀ (i : Fin 3),
                        SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (B i) y =
                          -PhyslibElectromagnetism.Curved.Slice.curl3 E i y) ∧
                    (∀ᶠ (y : SpaceTime) in nhds p,
                        ∀ (i : Fin 3),
                          SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y =
                            PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y) ∧
                      SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time ρ p +
                          PhyslibElectromagnetism.Curved.Slice.div3 J p =
                        0) :
  PhyslibElectromagnetism.Curved.Slice.div3 B (PhyslibElectromagnetism.Curved.Slice.advance x T) =
      PhyslibElectromagnetism.Curved.Slice.div3 B x ∧
    PhyslibElectromagnetism.Curved.Slice.div3 D (PhyslibElectromagnetism.Curved.Slice.advance x T) -
        ρ (PhyslibElectromagnetism.Curved.Slice.advance x T) =
      PhyslibElectromagnetism.Curved.Slice.div3 D x - ρ x
```

Hypotheses:

- `ht : 0 ≤ T`
- `h : ∀ t ∈ Set.Icc 0 T, have p := PhyslibElectromagnetism.Curved.Slice.advance x t; PhyslibElectromagnetism.Curved.Slice.regular B p ∧ PhyslibElectromagnetism.Curved.Slice.regular E p ∧ PhyslibElectromagnetism.Curved.Slice.regular D p ∧ PhyslibElectromagnetism.Curved.Slice.regular H p ∧ DifferentiableAt ℝ ρ p ∧ (∀ (i : Fin 3), DifferentiableAt ℝ (J i) p) ∧ (∀ᶠ (y : SpaceTime) in nhds p, ∀ (i : Fin 3), SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (B i) y = -PhyslibElectromagnetism.Curved.Slice.curl3 E i y) ∧ (∀ᶠ (y : SpaceTime) in nhds p, ∀ (i : Fin 3), SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time (D i) y = PhyslibElectromagnetism.Curved.Slice.curl3 H i y - J i y) ∧ SpaceTime.deriv PhyslibElectromagnetism.Curved.Slice.time ρ p + PhyslibElectromagnetism.Curved.Slice.div3 J p = 0`

### `PhyslibElectromagnetism.Curved.Slice.discrete_transport`

Exact error transport after n staggered updates of coordinate densities.
E, H and J denote time integrals over one step, including metric factors
where required. Commuting spatial differences are essential. No time
independence of the metric or constitutive solver is required.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.discrete_transport.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (dx dy dz : V →+ V) (hxy : Function.Commute ⇑dx ⇑dy) (hyz : Function.Commute ⇑dy ⇑dz)
  (hzx : Function.Commute ⇑dz ⇑dx) (B D E H J : ℕ → V × V × V) (q : ℕ → V)
  (hf : ∀ (m : ℕ), B (m + 1) = B m - PhyslibElectromagnetism.Discrete.curl dx dy dz (E m))
  (ha : ∀ (m : ℕ), D (m + 1) = D m + PhyslibElectromagnetism.Discrete.curl dx dy dz (H m) - J m)
  (n : ℕ) :
  PhyslibElectromagnetism.Discrete.divergence dx dy dz (B n) =
      PhyslibElectromagnetism.Discrete.divergence dx dy dz (B 0) ∧
    PhyslibElectromagnetism.Discrete.divergence dx dy dz (D n) - q n =
      PhyslibElectromagnetism.Discrete.divergence dx dy dz (D 0) - q 0 -
        ∑ m ∈ Finset.range n,
          (q (m + 1) - q m + PhyslibElectromagnetism.Discrete.divergence dx dy dz (J m))
```

Hypotheses:

- `hxy : Function.Commute ⇑dx ⇑dy`
- `hyz : Function.Commute ⇑dy ⇑dz`
- `hzx : Function.Commute ⇑dz ⇑dx`
- `hf : ∀ (m : ℕ), B (m + 1) = B m - PhyslibElectromagnetism.Discrete.curl dx dy dz (E m)`
- `ha : ∀ (m : ℕ), D (m + 1) = D m + PhyslibElectromagnetism.Discrete.curl dx dy dz (H m) - J m`

### `PhyslibElectromagnetism.Curved.Slice.discrete_bound`

Finite-time convergence of the electric constraint. A per-step
continuity defect of size C h^(p+1) costs at most T C h^p by time T.
This controls the Gauss residual only, independently of wave errors.

```lean
theorem PhyslibElectromagnetism.Curved.Slice.discrete_bound.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  (dx dy dz : V →+ V) (hxy : Function.Commute ⇑dx ⇑dy) (hyz : Function.Commute ⇑dy ⇑dz)
  (hzx : Function.Commute ⇑dz ⇑dx) (B D E H J : ℕ → V × V × V) (q : ℕ → V)
  (hf : ∀ (m : ℕ), B (m + 1) = B m - PhyslibElectromagnetism.Discrete.curl dx dy dz (E m))
  (ha : ∀ (m : ℕ), D (m + 1) = D m + PhyslibElectromagnetism.Discrete.curl dx dy dz (H m) - J m)
  (n p : ℕ) {h C T : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ C) (ht : ↑n * h ≤ T)
  (herr :
    ∀ m < n,
      ‖q (m + 1) - q m + PhyslibElectromagnetism.Discrete.divergence dx dy dz (J m)‖ ≤
        C * h ^ (p + 1)) :
  ‖PhyslibElectromagnetism.Discrete.divergence dx dy dz (D n) - q n‖ ≤
    ‖PhyslibElectromagnetism.Discrete.divergence dx dy dz (D 0) - q 0‖ + T * C * h ^ p
```

Hypotheses:

- `hxy : Function.Commute ⇑dx ⇑dy`
- `hyz : Function.Commute ⇑dy ⇑dz`
- `hzx : Function.Commute ⇑dz ⇑dx`
- `hf : ∀ (m : ℕ), B (m + 1) = B m - PhyslibElectromagnetism.Discrete.curl dx dy dz (E m)`
- `ha : ∀ (m : ℕ), D (m + 1) = D m + PhyslibElectromagnetism.Discrete.curl dx dy dz (H m) - J m`
- `hh : 0 ≤ h`
- `hc : 0 ≤ C`
- `ht : ↑n * h ≤ T`
- `herr : ∀ m < n, ‖q (m + 1) - q m + PhyslibElectromagnetism.Discrete.divergence dx dy dz (J m)‖ ≤ C * h ^ (p + 1)`
