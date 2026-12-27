# Two-sided Fresnel scattering in a fixed tangential basis

Module `PhyslibElectromagnetism.Optics.Fresnel`, source [`PhyslibElectromagnetism/Optics/Fresnel.lean`](../../../PhyslibElectromagnetism/Optics/Fresnel.lean).

Take one propagating mode on each side of a planar interface with no sheet
sources. The normal points from side 1 to side 2. Use the same tangential E
basis for both directions. H is measured along the normal crossed with that
basis, so its signed ratio to E is +Y for forward and −Y for backward waves.
Y is a positive real admittance in siemens. For ordinary lossless isotropic
media it is cos θ / Z for TE and 1 / (Z cos θ) for TM with wave impedance
Z > 0, positive cosines and phase-matched tangential wavevectors. These are
inputs. Snell geometry, grazing incidence and evanescence are outside the model.

Incoming amplitudes a and b are either quadrature of the tangential electric
peak phasors in V/m at the interface. Add the results for both quadratures
and divide by two to obtain time-averaged normal power per area in W/m².

### `PhyslibElectromagnetism.Fresnel.outgoing`

Outgoing tangential E on the first side for incident amplitudes a and b.
Swap the sides and incident amplitudes for the second outgoing wave.

```lean
def PhyslibElectromagnetism.Fresnel.outgoing (y₁ y₂ a b : ℝ) : ℝ
```

Definition:

```lean
noncomputable def outgoing (y₁ y₂ a b : ℝ) : ℝ :=
  ((y₁ - y₂) * a + 2 * y₂ * b) / (y₁ + y₂)
```

### `PhyslibElectromagnetism.Fresnel.boundary_iff`

With positive real admittances the two outgoing amplitudes are the unique
solution of the tangential E and H continuity equations, in that order.

```lean
theorem PhyslibElectromagnetism.Fresnel.boundary_iff {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (a b c d : ℝ) :
  a + c = d + b ∧ y₁ * (a - c) = y₂ * (d - b) ↔
    c = PhyslibElectromagnetism.Fresnel.outgoing y₁ y₂ a b ∧
      d = PhyslibElectromagnetism.Fresnel.outgoing y₂ y₁ b a
```

Hypotheses:

- `h₁ : 0 < y₁`
- `h₂ : 0 < y₂`

### `PhyslibElectromagnetism.Fresnel.power_balance`

Lossless scattering conserves the total incoming normal power, including
interference between arbitrary simultaneous inputs, for positive admittances.

```lean
theorem PhyslibElectromagnetism.Fresnel.power_balance {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) (a b : ℝ) :
  y₁ * PhyslibElectromagnetism.Fresnel.outgoing y₁ y₂ a b ^ 2 +
      y₂ * PhyslibElectromagnetism.Fresnel.outgoing y₂ y₁ b a ^ 2 =
    y₁ * a ^ 2 + y₂ * b ^ 2
```

Hypotheses:

- `h₁ : 0 < y₁`
- `h₂ : 0 < y₂`

### `PhyslibElectromagnetism.Fresnel.one_sided`

One unit incident from side 1 gives the usual tangential reflection
and transmission coefficients, with the same reflected basis for TE and TM.

```lean
theorem PhyslibElectromagnetism.Fresnel.one_sided (y₁ y₂ : ℝ) :
  PhyslibElectromagnetism.Fresnel.outgoing y₁ y₂ 1 0 = (y₁ - y₂) / (y₁ + y₂) ∧
    PhyslibElectromagnetism.Fresnel.outgoing y₂ y₁ 0 1 = 2 * y₁ / (y₁ + y₂)
```

### `PhyslibElectromagnetism.Fresnel.fractions`

Reflected and transmitted fractions sum to one. The squared transmitted
amplitude is weighted by the admittance ratio for positive admittances.

```lean
theorem PhyslibElectromagnetism.Fresnel.fractions {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
  ((y₁ - y₂) / (y₁ + y₂)) ^ 2 + y₂ / y₁ * (2 * y₁ / (y₁ + y₂)) ^ 2 = 1
```

Hypotheses:

- `h₁ : 0 < y₁`
- `h₂ : 0 < y₂`

### `PhyslibElectromagnetism.Fresnel.air_glass`

A shared admittance scale cancels. Air to glass at normal incidence
with admittance ratio 3/2 gives negative reflected tangential E.

```lean
theorem PhyslibElectromagnetism.Fresnel.air_glass {y : ℝ} (hy : 0 < y) :
  PhyslibElectromagnetism.Fresnel.outgoing y (3 * y / 2) 1 0 = -1 / 5 ∧
    PhyslibElectromagnetism.Fresnel.outgoing (3 * y / 2) y 0 1 = 4 / 5
```

Hypotheses:

- `hy : 0 < y`
