# A family of compressive magnetised shocks

Module `PhyslibElectromagnetism.Curved.ShockFamily`, source [`PhyslibElectromagnetism/Curved/ShockFamily.lean`](../../../PhyslibElectromagnetism/Curved/ShockFamily.lean).

Use the gamma-law equation of state with γ = 2. Vary b/n = k, assigning
the rest of the fixed total pressure to thermal pressure. The family
exists for k²/(8π) < 15/32 and includes genuinely magnetised states.
The tangential magnetic field grows across the shock while the
tangential electric field is continuous.

### `PhyslibElectromagnetism.Curved.Shock.magneticRatio`

Magnetic pressure divided by n² when b/n = k.

```lean
def PhyslibElectromagnetism.Curved.Shock.magneticRatio (k : ℝ) : ℝ
```

Definition:

```lean
def magneticRatio (k : ℝ) := k^2/(8*Real.pi)
```

### `PhyslibElectromagnetism.Curved.Shock.thermal_pos`

Positivity of the thermal part after subtracting magnetic pressure.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.thermal_pos {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) (n C : ℝ) (hn : 0 < n)
  (hc : 15 / 32 ≤ C) : 0 < n ^ 2 * (C - PhyslibElectromagnetism.Curved.Shock.magneticRatio k)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32`
- `hn : 0 < n`
- `hc : 15 / 32 ≤ C`

### `PhyslibElectromagnetism.Curved.Shock.upstream`

Upstream flow with v = 15/17 and unit baryon flux.

```lean
def PhyslibElectromagnetism.Curved.Shock.upstream {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  PhyslibElectromagnetism.Curved.Shock.State
```

Definition:

```lean
def upstream (h : magneticRatio k < 15/32) : State :=
  let p := (8/15 : ℝ)^2 * (15/32 - magneticRatio k)
  ⟨8/15, 8/15+p, p, 8/15*k, 17/8, 15/8, by norm_num,
    thermal_pos h _ _ (by norm_num) le_rfl, by norm_num, by norm_num⟩
```

### `PhyslibElectromagnetism.Curved.Shock.downstream`

Downstream flow with v = 3/5 and the same unit baryon flux.

```lean
def PhyslibElectromagnetism.Curved.Shock.downstream {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  PhyslibElectromagnetism.Curved.Shock.State
```

Definition:

```lean
def downstream (h : magneticRatio k < 15/32) : State :=
  let p := (4/3 : ℝ)^2 * (93/160 - magneticRatio k)
  ⟨4/3, 4/3+p, p, 4/3*k, 5/4, 3/4, by norm_num,
    thermal_pos h _ _ (by norm_num) (by norm_num), by norm_num, by norm_num⟩
```

### `PhyslibElectromagnetism.Curved.Shock.gamma_law`

Both states obey p = (γ−1)(e−n) with γ = 2.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.gamma_law {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  (PhyslibElectromagnetism.Curved.Shock.upstream h).p =
      (PhyslibElectromagnetism.Curved.Shock.upstream h).e -
        (PhyslibElectromagnetism.Curved.Shock.upstream h).n ∧
    (PhyslibElectromagnetism.Curved.Shock.downstream h).p =
      (PhyslibElectromagnetism.Curved.Shock.downstream h).e -
        (PhyslibElectromagnetism.Curved.Shock.downstream h).n
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32`

### `PhyslibElectromagnetism.Curved.Shock.shock_solution`

Every member of the family solves all the weak conservation equations.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.shock_solution {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  PhyslibElectromagnetism.Curved.Shock.balances (PhyslibElectromagnetism.Curved.Shock.upstream h)
    (PhyslibElectromagnetism.Curved.Shock.downstream h)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32`

### `PhyslibElectromagnetism.Curved.Shock.entropy_increase`

The downstream entropy strictly exceeds the upstream entropy.
Reversing the jump therefore violates the weak entropy condition.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.entropy_increase {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  (PhyslibElectromagnetism.Curved.Shock.upstream h).specific 2 <
    (PhyslibElectromagnetism.Curved.Shock.downstream h).specific 2
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32`

### `PhyslibElectromagnetism.Curved.Shock.admissible`

Entropy selects one orientation although both jumps conserve all
three families of currents.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.admissible {k : ℝ}
  (h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32) :
  PhyslibElectromagnetism.Curved.Shock.production 0
      ((PhyslibElectromagnetism.Curved.Shock.upstream h).entropyCurrent 2)
      ((PhyslibElectromagnetism.Curved.Shock.downstream h).entropyCurrent 2) ∧
    PhyslibElectromagnetism.Curved.Shock.balances
        (PhyslibElectromagnetism.Curved.Shock.downstream h)
        (PhyslibElectromagnetism.Curved.Shock.upstream h) ∧
      ¬PhyslibElectromagnetism.Curved.Shock.production 0
          ((PhyslibElectromagnetism.Curved.Shock.downstream h).entropyCurrent 2)
          ((PhyslibElectromagnetism.Curved.Shock.upstream h).entropyCurrent 2)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32`

### `PhyslibElectromagnetism.Curved.Shock.magnetised`

A nonzero field is permitted. In particular k = √π/2 gives
magnetic pressure divided by n² equal to 1/32.

```lean
theorem PhyslibElectromagnetism.Curved.Shock.magnetised :
  ∃ k, k ≠ 0 ∧ PhyslibElectromagnetism.Curved.Shock.magneticRatio k < 15 / 32
```
