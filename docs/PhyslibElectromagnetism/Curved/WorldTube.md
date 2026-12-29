# Maxwell stress on a tube of fixed retarded distance

Module `PhyslibElectromagnetism.Curved.WorldTube`, source [`PhyslibElectromagnetism/Curved/WorldTube.lean`](../../../PhyslibElectromagnetism/Curved/WorldTube.lean).

In flat spacetime, use the rest frame at the retarded event with Gaussian
charge q, c = 1 and signature (−,+,+,+). The spatial axes at each ray point
along increasing radius, polar angle and azimuth. The polar axis of the
sphere is the acceleration, with magnitude α and direction cosine z. The
side R = constant is parametrised by emission proper time and solid angle,
with area covector R² dR per unit proper time and solid angle. The time
component of dR contributes to the flux. No end caps are included.

The stress tensor uses the full retarded field of
`RadiationReaction.field_eq`. For R > 0 angular integration retains a term
proportional to the acceleration divided by R. The coefficient equals the
exterior Coulomb energy at the same radius. These calculations concern the
external field only and do not assign a value to the field on the worldline.

### `PhyslibElectromagnetism.Curved.RadiationReaction.normal`

Normal covector of a constant retarded-distance surface, directed
outwards. It is not normalised to unit length.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.normal (R α z : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def normal (R α z : ℝ) (i : Idx) :=
  if i = time then -(R*α*z) else if i = R₁ then 1+R*α*z else 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.normal_eq`

The normal comes from the gradient of the actual retarded distance,
including the change of the emission time along a ray.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.normal_eq
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv i (PhyslibElectromagnetism.Curved.RadiationReaction.distance Y u τ) x =
    PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z i
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.area`

Local area determinant per unit solid angle. The first column is
a surface tangent with dτ = 1 and dR = 0, the second is the crossing
vector and the last two are orthogonal angular displacements on the sphere.
Transport of the angular basis can contribute arbitrary transverse speeds.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.area (R α z : ℝ)
  (v J : PhyslibElectromagnetism.Curved.Form)
  (ht :
    v PhyslibElectromagnetism.Curved.Slice.time - v (PhyslibElectromagnetism.Curved.Slice.space 0) =
      1)
  (hr :
    PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z
            PhyslibElectromagnetism.Curved.Slice.time *
          v PhyslibElectromagnetism.Curved.Slice.time +
        PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z
            (PhyslibElectromagnetism.Curved.Slice.space 0) *
          v (PhyslibElectromagnetism.Curved.Slice.space 0) =
      0) :
  !![v PhyslibElectromagnetism.Curved.Slice.time, J PhyslibElectromagnetism.Curved.Slice.time, 0, 0;
        v (PhyslibElectromagnetism.Curved.Slice.space 0),
          J (PhyslibElectromagnetism.Curved.Slice.space 0), 0, 0;
        v (PhyslibElectromagnetism.Curved.Slice.space 1),
          J (PhyslibElectromagnetism.Curved.Slice.space 1), R, 0;
        v (PhyslibElectromagnetism.Curved.Slice.space 2),
          J (PhyslibElectromagnetism.Curved.Slice.space 2), 0, R].det =
    R ^ 2 *
      (PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z
            PhyslibElectromagnetism.Curved.Slice.time *
          J PhyslibElectromagnetism.Curved.Slice.time +
        PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z
            (PhyslibElectromagnetism.Curved.Slice.space 0) *
          J (PhyslibElectromagnetism.Curved.Slice.space 0))
```

Hypotheses:

- `ht : v PhyslibElectromagnetism.Curved.Slice.time - v (PhyslibElectromagnetism.Curved.Slice.space 0) = 1`
- `hr : PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z PhyslibElectromagnetism.Curved.Slice.time * v PhyslibElectromagnetism.Curved.Slice.time + PhyslibElectromagnetism.Curved.RadiationReaction.normal R α z (PhyslibElectromagnetism.Curved.Slice.space 0) * v (PhyslibElectromagnetism.Curved.Slice.space 0) = 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.crossing`

Outgoing four-momentum of the field per unit emission proper time
and solid angle. Both indices of the covariant stress are raised.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.crossing (R α z : ℝ)
  (F : PhyslibElectromagnetism.Curved.Tensor) (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def crossing (R α z : ℝ) (F : Tensor) (j : Idx) :=
  R^2 * (if j = time then -1 else 1) *
    (-normal R α z time * stress eta eta F time j +
      normal R α z R₁ * stress eta eta F R₁ j)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.sideEnergy`

Energy rate per unit direction cosine, including the moving surface.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.sideEnergy (q R α z : ℝ) : ℝ
```

Definition:

```lean
def sideEnergy (q R α z : ℝ) :=
  2 * Real.pi * crossing R α z (retarded q α R z) time
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.sideAxial`

Axial momentum rate per unit direction cosine, obtained by projecting
radial and polar momentum on the acceleration axis.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.sideAxial (q R α z : ℝ) : ℝ
```

Definition:

```lean
def sideAxial (q R α z : ℝ) :=
  let J := crossing R α z (retarded q α R z)
  2 * Real.pi * (z * J R₁ - Real.sqrt (1-z^2) * J Θ₂)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.energy_profile`

The moving surface adds an odd term to the power per unit cosine.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.energy_profile (q α : ℝ) {R z : ℝ} (hr : 0 < R)
  (hz : z ∈ Set.Icc (-1) 1) :
  PhyslibElectromagnetism.Curved.RadiationReaction.sideEnergy q R α z =
    q ^ 2 * α ^ 2 / 2 * (1 - z ^ 2) - q ^ 2 * α * z / (4 * R)
```

Hypotheses:

- `hr : 0 < R`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.RadiationReaction.axial_profile`

Axial momentum profile. Both the Coulomb pressure and the transverse
stress enter the term of order 1/R.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.axial_profile (q α : ℝ) {R z : ℝ} (hr : 0 < R)
  (hz : z ∈ Set.Icc (-1) 1) :
  PhyslibElectromagnetism.Curved.RadiationReaction.sideAxial q R α z =
    z * (q ^ 2 * α ^ 2 / 2 * (1 - z ^ 2)) - q ^ 2 * z / (4 * R ^ 2) +
      q ^ 2 * α / (4 * R) * (2 - 3 * z ^ 2)
```

Hypotheses:

- `hr : 0 < R`
- `hz : z ∈ Set.Icc (-1) 1`

### `PhyslibElectromagnetism.Curved.RadiationReaction.crossing_eq`

The current through the tube is the contraction of the gradient of
retarded distance with the Maxwell stress of the differentiated potential.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.crossing_eq
  {Y u : ℝ → PhyslibElectromagnetism.Curved.Form} {τ : SpaceTime → ℝ} {x : SpaceTime} {R α z : ℝ}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z) (q : ℝ)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.RadiationReaction.crossing R α z
      (PhyslibElectromagnetism.Curved.RadiationReaction.retarded q α R z) j =
    R ^ 2 *
      ∑ i,
        SpaceTime.deriv i (PhyslibElectromagnetism.Curved.RadiationReaction.distance Y u τ) x *
          PhyslibElectromagnetism.Curved.raise PhyslibElectromagnetism.Curved.Fluid.eta
            (PhyslibElectromagnetism.Curved.stress PhyslibElectromagnetism.Curved.Fluid.eta
              PhyslibElectromagnetism.Curved.Fluid.eta
              (PhyslibElectromagnetism.Curved.field
                (PhyslibElectromagnetism.Curved.RadiationReaction.lienardWiechert q Y u τ) x))
            i j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.Emission Y u τ x R α z`

### `PhyslibElectromagnetism.Curved.RadiationReaction.transverse_average`

Both transverse momentum components integrate to zero around each
latitude. The two coefficients are the meridional and azimuthal
projections. Rotating the transverse measurement axis changes them but
does not affect the cancellation.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.transverse_average (A B : ℝ) :
  ∫ (φ : ℝ) in 0..2 * Real.pi, A * Real.cos φ - B * Real.sin φ = 0
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.side_energy`

Exact rest energy flux from Maxwell stress on a positive-radius
tube. Radiation survives and the odd correction cancels.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.side_energy (q α : ℝ) {R : ℝ} (hr : 0 < R) :
  ∫ (z : ℝ) in -1..1, PhyslibElectromagnetism.Curved.RadiationReaction.sideEnergy q R α z =
    PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q * α ^ 2
```

Hypotheses:

- `hr : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass`

Coulomb mass counterterm in units c = 1.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass (q R : ℝ) : ℝ
```

Definition:

```lean
def coulombMass (q R : ℝ) := q^2 / (2*R)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.side_axial`

Exact longitudinal momentum rate at any positive R. The coefficient
is the exterior electrostatic energy and diverges as 1/R for q ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.side_axial (q α : ℝ) {R : ℝ} (hr : 0 < R) :
  ∫ (z : ℝ) in -1..1, PhyslibElectromagnetism.Curved.RadiationReaction.sideAxial q R α z =
    PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q R * α
```

Hypotheses:

- `hr : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.tubeFlux`

The rest-frame energy and axial momentum fluxes assembled in the
four-velocity and acceleration directions. At a = 0 the second integral is
zero and the quotient a/|a| is taken to be zero.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.tubeFlux (q R : ℝ)
  (v a : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def tubeFlux (q R : ℝ) (v a : Form) (i : Idx) :=
  let α := Real.sqrt (mink a a)
  (∫ z in (-1 : ℝ)..1, sideEnergy q R α z) * v i +
    (∫ z in (-1 : ℝ)..1, sideAxial q R α z) * (a i / α)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.tube_flux`

Covariant tube flux at any regular event with future unit velocity
and a = du/dτ. It includes the radiation and a Coulomb term.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.tube_flux (q : ℝ) {R t : ℝ} (hr : 0 < R)
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.RadiationReaction.tubeFlux q R (u t) (a t) i =
    PhyslibElectromagnetism.Curved.RadiationReaction.power q (a t) * u t i +
      PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q R * a t i
```

Hypotheses:

- `hr : 0 < R`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.shell`

Electrostatic energy per unit radius for a stationary source. The
angular factor is the area of the sphere.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.shell (q r : ℝ) : ℝ
```

Definition:

```lean
def shell (q r : ℝ) :=
  4 * Real.pi * r^2 * stress eta eta (retarded q 0 r 0) time time
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.annulus`

Annular electrostatic energy directly from the Maxwell stress.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.annulus (q : ℝ) {R S : ℝ} (hR : 0 < R)
  (hS : R ≤ S) :
  ∫ (r : ℝ) in R..S, PhyslibElectromagnetism.Curved.RadiationReaction.shell q r =
    PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q R -
      PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q S
```

Hypotheses:

- `hR : 0 < R`
- `hS : R ≤ S`

### `PhyslibElectromagnetism.Curved.RadiationReaction.exterior_energy`

The complete exterior Coulomb energy is exactly the inertial
coefficient in the tube flux.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.exterior_energy (q : ℝ) {R : ℝ} (hR : 0 < R) :
  Filter.Tendsto
    (fun S => ∫ (r : ℝ) in R..S, PhyslibElectromagnetism.Curved.RadiationReaction.shell q r)
    Filter.atTop (nhds (PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q R))
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibElectromagnetism.Curved.RadiationReaction.projectRay`

A linear observation of the three-dimensional angular flux. The
coefficients c₀,c₁,c₂,c₃ act on rest-frame energy and on the two transverse
and axial momenta in fixed Cartesian axes. The three components of J itself
are in the rotating spherical basis.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.projectRay
  (c J : PhyslibElectromagnetism.Curved.Form) (z φ : ℝ) : ℝ
```

Definition:

```lean
def projectRay (c : Form) (J : Form) (z φ : ℝ) :=
  let h := Real.sqrt (1-z^2)
  let k := h * J R₁ + z * J Θ₂
  let A := c R₁ * k + c Θ₂ * J Φ₃
  let B := c R₁ * J Φ₃ - c Θ₂ * k
  c time * J time + c Φ₃ * (z * J R₁ - h * J Θ₂) +
    (A * Real.cos φ - B * Real.sin φ)
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.frame_flux`

Angular integration of the full current in any fixed inertial
component. Only two entries of a rest-to-laboratory frame row c matter.
It sends the rest time axis to u and the axial acceleration to a. Its
other two entries cancel, without imposing a preferred transverse basis.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.frame_flux (q : ℝ) {R t : ℝ} (hr : 0 < R)
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (i : PhyslibElectromagnetism.Curved.Idx) (c : PhyslibElectromagnetism.Curved.Form)
  (ht : c PhyslibElectromagnetism.Curved.Slice.time = u t i)
  (ha :
    c (PhyslibElectromagnetism.Curved.Slice.space 2) *
        √(PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t)) =
      a t i) :
  have α := √(PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t));
  ∫ (z : ℝ) in -1..1,
      ∫ (φ : ℝ) in 0..2 * Real.pi,
        PhyslibElectromagnetism.Curved.RadiationReaction.projectRay c
          (PhyslibElectromagnetism.Curved.RadiationReaction.crossing R α z
            (PhyslibElectromagnetism.Curved.RadiationReaction.retarded q α R z))
          z φ =
    PhyslibElectromagnetism.Curved.RadiationReaction.tubeFlux q R (u t) (a t) i
```

Hypotheses:

- `hr : 0 < R`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `ht : c PhyslibElectromagnetism.Curved.Slice.time = u t i`
- `ha : c (PhyslibElectromagnetism.Curved.Slice.space 2) * √(PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t)) = a t i`
