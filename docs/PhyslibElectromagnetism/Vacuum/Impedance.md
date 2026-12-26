# Impedance of free space

Module `PhyslibElectromagnetism.Vacuum.Impedance`, source [`PhyslibElectromagnetism/Vacuum/Impedance.lean`](../../../PhyslibElectromagnetism/Vacuum/Impedance.lean).

Physlib's `FreeSpace` contains positive permittivity and permeability and defines
the speed of light from them. These scalar identities use that same convention.
Identifying the impedance with the ratio of electric and magnetic field strengths
in a travelling wave requires a separate argument about the fields.

### `PhyslibElectromagnetism.vacuumImpedance`

The vacuum impedance Z₀ = μ₀ c, in ohms when the inputs are in SI units.

```lean
def PhyslibElectromagnetism.vacuumImpedance (F : Electromagnetism.FreeSpace) : ℝ
```

Definition:

```lean
noncomputable def vacuumImpedance : ℝ := F.μ₀ * (F.c : ℝ)
```

### `PhyslibElectromagnetism.vacuumImpedance_pos`

Positive material constants in `FreeSpace` give a positive impedance.

```lean
theorem PhyslibElectromagnetism.vacuumImpedance_pos (F : Electromagnetism.FreeSpace) :
  0 < PhyslibElectromagnetism.vacuumImpedance F
```

### `PhyslibElectromagnetism.vacuumImpedance_sq`

The square of the vacuum impedance is μ₀ / ε₀.

```lean
theorem PhyslibElectromagnetism.vacuumImpedance_sq (F : Electromagnetism.FreeSpace) :
  PhyslibElectromagnetism.vacuumImpedance F ^ 2 = F.μ₀ / F.ε₀
```

### `PhyslibElectromagnetism.vacuumImpedance_eq_one_div`

The alternative expression 1 / (ε₀ c) agrees with μ₀ c.

```lean
theorem PhyslibElectromagnetism.vacuumImpedance_eq_one_div (F : Electromagnetism.FreeSpace) :
  PhyslibElectromagnetism.vacuumImpedance F = 1 / (F.ε₀ * F.c.val)
```
