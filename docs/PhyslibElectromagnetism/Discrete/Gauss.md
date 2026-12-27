# Discrete Gauss constraint with sources

Module `PhyslibElectromagnetism.Discrete.Gauss`, source [`PhyslibElectromagnetism/Discrete/Gauss.lean`](../../../PhyslibElectromagnetism/Discrete/Gauss.lean).

Take three commuting additive spatial differences on a common sample space.
For example, subtract each value from its neighbour on an infinite or periodic
Cartesian grid. Place components on compatible staggered sites. In SI include
the reciprocal pitch in each difference, so D is in C/m² and ρ in C/m³.
H and J below are time integrals over one step, in A s/m and C/m².
Use right-handed axes, ∂D/∂t = curl H − J, with J the free current.
No constitutive law is required. Boundary closures must separately justify
the commutation hypotheses. The result also applies to nonzero initial error.

### `PhyslibElectromagnetism.Discrete.divergence`

Discrete divergence in the chosen orientation.

```lean
def PhyslibElectromagnetism.Discrete.divergence.{u_1} {V : Type u_1} [AddCommGroup V] (x y z : V →+ V)
  (f : V × V × V) : V
```

Definition:

```lean
def divergence (f : V × V × V) : V := x f.1 + y f.2.1 + z f.2.2
```

### `PhyslibElectromagnetism.Discrete.curl`

Discrete right-handed curl.

```lean
def PhyslibElectromagnetism.Discrete.curl.{u_1} {V : Type u_1} [AddCommGroup V] (x y z : V →+ V)
  (f : V × V × V) : V × V × V
```

Definition:

```lean
def curl (f : V × V × V) : V × V × V :=
  (y f.2.2 - z f.2.1, z f.1 - x f.2.2, x f.2.1 - y f.1)
```

### `PhyslibElectromagnetism.Discrete.div_curl`

Pairwise commuting differences cancel every mixed term, without
interpolating any field onto the other field's sites.

```lean
theorem PhyslibElectromagnetism.Discrete.div_curl.{u_1} {V : Type u_1} [AddCommGroup V] (x y z : V →+ V)
  (hxy : Function.Commute ⇑x ⇑y) (hyz : Function.Commute ⇑y ⇑z) (hzx : Function.Commute ⇑z ⇑x)
  (f : V × V × V) :
  PhyslibElectromagnetism.Discrete.divergence x y z
      (PhyslibElectromagnetism.Discrete.curl x y z f) =
    0
```

Hypotheses:

- `hxy : Function.Commute ⇑x ⇑y`
- `hyz : Function.Commute ⇑y ⇑z`
- `hzx : Function.Commute ⇑z ⇑x`

### `PhyslibElectromagnetism.Discrete.gauss_iff_continuity`

Under the integrated Ampère update, the change of Gauss residual is the
negative continuity residual. Thus local charge conservation is necessary as
well as sufficient for preserving the constraint.

```lean
theorem PhyslibElectromagnetism.Discrete.gauss_iff_continuity.{u_1} {V : Type u_1} [AddCommGroup V]
  (x y z : V →+ V) (hxy : Function.Commute ⇑x ⇑y) (hyz : Function.Commute ⇑y ⇑z)
  (hzx : Function.Commute ⇑z ⇑x) (D H J : V × V × V) (ρ ρ' : V) :
  PhyslibElectromagnetism.Discrete.divergence x y z
          (D + PhyslibElectromagnetism.Discrete.curl x y z H - J) -
        ρ' =
      PhyslibElectromagnetism.Discrete.divergence x y z D - ρ ↔
    ρ' - ρ + PhyslibElectromagnetism.Discrete.divergence x y z J = 0
```

Hypotheses:

- `hxy : Function.Commute ⇑x ⇑y`
- `hyz : Function.Commute ⇑y ⇑z`
- `hzx : Function.Commute ⇑z ⇑x`
