# Local material, flux and phase laws for transformation optics

Module `PhyslibElectromagnetism.Metamaterials.Transformation`, source [`PhyslibElectromagnetism/Metamaterials/Transformation.lean`](../../../PhyslibElectromagnetism/Metamaterials/Transformation.lean).

J is the Jacobian of an orientation-preserving map from virtual to
physical Cartesian coordinates in metres, at a smooth regular point.
T is a relative electric or magnetic tensor. The physical electric
field, magnetic field and wave covector pull back by Jᵀ. The cross
product uses right-handed Cartesian axes. Real field components are
instantaneous or a single quadrature of exp(+iωt). For mean power,
sum the two quadrature cross products and divide by two.

These local identities exclude the singular surface of an ideal cloak.
They do not impose boundary conditions or establish global invisibility.

### `PhyslibElectromagnetism.Transformation.push`

Relative material tensor in the new frame. Use on regular Jacobians.

```lean
def PhyslibElectromagnetism.Transformation.push {n : Type} [Fintype n] [DecidableEq n]
  (J T : Matrix n n ℝ) : Matrix n n ℝ
```

Definition:

```lean
def push (J T : Matrix n n ℝ) : Matrix n n ℝ := J.det⁻¹ • (J * T * Jᵀ)
```

### `PhyslibElectromagnetism.Transformation.compose`

Pushing a material through two coordinate maps agrees with the
Jacobian of their composite, in the order J then K.

```lean
theorem PhyslibElectromagnetism.Transformation.compose {n : Type} [Fintype n] [DecidableEq n]
  (J K T : Matrix n n ℝ) :
  PhyslibElectromagnetism.Transformation.push K (PhyslibElectromagnetism.Transformation.push J T) =
    PhyslibElectromagnetism.Transformation.push (K * J) T
```

### `PhyslibElectromagnetism.Transformation.constitutive`

Pulling the physical field E back to virtual space and then applying
the original constitutive law gives the same physical displacement after
the flux transformation J/det J. The formula works for either E or H.

```lean
theorem PhyslibElectromagnetism.Transformation.constitutive {n : Type} [Fintype n] [DecidableEq n]
  (J T : Matrix n n ℝ) (E : n → ℝ) :
  (PhyslibElectromagnetism.Transformation.push J T).mulVec E =
    J.det⁻¹ • J.mulVec (T.mulVec (J.transpose.mulVec E))
```

### `PhyslibElectromagnetism.Transformation.pullback`

A nonsingular positive Jacobian transports virtual covectors by
inverse transpose, including the spatial phase gradient in rad/m.

```lean
theorem PhyslibElectromagnetism.Transformation.pullback {n : Type} [Fintype n] [DecidableEq n]
  (J : Matrix n n ℝ) (hJ : 0 < J.det) (k : n → ℝ) : J.transpose.mulVec (J.transpose⁻¹.mulVec k) = k
```

Hypotheses:

- `hJ : 0 < J.det`

### `PhyslibElectromagnetism.Transformation.phase`

The local phase increment is unchanged when the wave covector and
the ray tangent transform contragrediently.

```lean
theorem PhyslibElectromagnetism.Transformation.phase {n : Type} [Fintype n] [DecidableEq n]
  (J : Matrix n n ℝ) (hJ : 0 < J.det) (k v : n → ℝ) : J.transpose⁻¹.mulVec k ⬝ᵥ J.mulVec v = k ⬝ᵥ v
```

Hypotheses:

- `hJ : 0 < J.det`

### `PhyslibElectromagnetism.Transformation.pairing`

The energy pairing between field and displacement acquires precisely
the inverse volume factor. For real symmetric nondispersive materials
this gives the scaling of the quadratic stored energy.

```lean
theorem PhyslibElectromagnetism.Transformation.pairing {n : Type} [Fintype n] [DecidableEq n]
  (J T : Matrix n n ℝ) (hJ : 0 < J.det) (E : n → ℝ) :
  J.det * E ⬝ᵥ (PhyslibElectromagnetism.Transformation.push J T).mulVec E =
    J.transpose.mulVec E ⬝ᵥ T.mulVec (J.transpose.mulVec E)
```

Hypotheses:

- `hJ : 0 < J.det`

### `PhyslibElectromagnetism.Transformation.poynting`

The virtual Poynting vector Eᵥ × Hᵥ maps by J/det J to the physical
one. The same identity transports the cross products in the plane-wave
curl equations. Here E and H are physical fields in V/m and A/m.

```lean
theorem PhyslibElectromagnetism.Transformation.poynting (J : Matrix (Fin 3) (Fin 3) ℝ) (E H : Fin 3 → ℝ) :
  J.mulVec ((crossProduct (J.transpose.mulVec E)) (J.transpose.mulVec H)) =
    J.det • (crossProduct E) H
```

### `PhyslibElectromagnetism.Transformation.cylinder`

A cylindrical ideal cloak maps virtual R to r = a + mR with radial,
azimuthal and axial stretches m, r/R and 1. At any interior point the
two in-plane principal responses are reciprocal.

```lean
theorem PhyslibElectromagnetism.Transformation.cylinder (a m R r : ℝ) (hm : 0 < m) (hR : 0 < R) (hr : 0 < r)
  (shape : r = a + m * R) :
  m ^ 2 / (m * (r / R)) = (r - a) / r ∧
    (r / R) ^ 2 / (m * (r / R)) = r / (r - a) ∧ 1 / (m * (r / R)) = (r - a) / (m ^ 2 * r)
```

Hypotheses:

- `hm : 0 < m`
- `hR : 0 < R`
- `hr : 0 < r`
- `shape : r = a + m * R`

### `PhyslibElectromagnetism.Transformation.concentration`

Inside a spherical concentrator an isotropic compression by 0 < s < 1
increases the axial Poynting flux density. The reduced cross-section
restores the incoming total power.

```lean
theorem PhyslibElectromagnetism.Transformation.concentration (s P : ℝ) (hs : 0 < s) (hc : s < 1)
  (hP : 0 < P) : P < s * P / s ^ 3 ∧ s ^ 2 * (s * P / s ^ 3) = P
```

Hypotheses:

- `hs : 0 < s`
- `hc : s < 1`
- `hP : 0 < P`
