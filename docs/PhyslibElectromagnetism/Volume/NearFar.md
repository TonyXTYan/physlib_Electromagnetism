# Transverse radiation from equivalent surface currents

Module `PhyslibElectromagnetism.Volume.NearFar`, source [`PhyslibElectromagnetism/Volume/NearFar.lean`](../../../PhyslibElectromagnetism/Volume/NearFar.lean).

Take peak phasors exp(+iωt) in a homogeneous lossless exterior with
positive impedance Z. Let u be the unit ray. The far-field integral
uses the electric current n × (Z H) and magnetic current −n × E with
outward surface normal n. After applying the common Fourier factors,
J and M denote one real quadrature of their integrals in matching
units. The shared spherical factor −ik exp(−ikr)/(4πr) is suppressed.

The radiation formula is an input. These results establish its vector
and flux properties, without assuming a particular surface mesh.

### `PhyslibElectromagnetism.NearFar.radiation`

One quadrature of the electric radiation vector.

```lean
def PhyslibElectromagnetism.NearFar.radiation (u J M : Fin 3 → ℝ) : Fin 3 → ℝ
```

Definition:

```lean
def radiation (u J M : Vec) : Vec := Dipole.transverse J u - u ⨯₃ M
```

### `PhyslibElectromagnetism.NearFar.transverse`

The ray carries no longitudinal electric component.

```lean
theorem PhyslibElectromagnetism.NearFar.transverse (u J M : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
  u ⬝ᵥ PhyslibElectromagnetism.NearFar.radiation u J M = 0
```

Hypotheses:

- `hu : u ⬝ᵥ u = 1`

### `PhyslibElectromagnetism.NearFar.radiated_flux`

Each quadrature of E and Z H = u × E has equal squared magnitude,
and its Poynting vector is parallel to the ray. Add the two quadrature
fluxes and divide by 2Z for the time average.

```lean
theorem PhyslibElectromagnetism.NearFar.radiated_flux (u J M : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
  have E := PhyslibElectromagnetism.NearFar.radiation u J M;
  have h := (crossProduct u) E;
  h ⬝ᵥ h = E ⬝ᵥ E ∧ (crossProduct E) h = (E ⬝ᵥ E) • u
```

Hypotheses:

- `hu : u ⬝ᵥ u = 1`

### `PhyslibElectromagnetism.NearFar.huygens_pair`

For the equivalent currents of an outward normal plane wave with
Z H = n × E the two terms reinforce on the forward ray and cancel on
the reverse ray. This fixes the relative sign of the magnetic current.

```lean
theorem PhyslibElectromagnetism.NearFar.huygens_pair (n E : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (he : n ⬝ᵥ E = 0) :
  have J := (crossProduct n) ((crossProduct n) E);
  have M := -(crossProduct n) E;
  PhyslibElectromagnetism.NearFar.radiation n J M = -E - E ∧
    PhyslibElectromagnetism.NearFar.radiation (-n) J M = 0
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`
- `he : n ⬝ᵥ E = 0`
