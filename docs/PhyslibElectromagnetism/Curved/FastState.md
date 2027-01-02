# Smooth transverse relativistic magnetofluids

Module `PhyslibElectromagnetism.Curved.FastState`, source [`PhyslibElectromagnetism/Curved/FastState.lean`](../../../PhyslibElectromagnetism/Curved/FastState.lean).

Use c = 1, unit baryon rest mass, Gaussian charge and signature
(−,+,+,+). Take a gamma-law gas with γ = 2, positive constant thermal
coefficient K = p/n² and constant signed comoving magnetic field per
baryon k = b/n. The fluid moves along x and its field points along z.
Write C = K + k²/(8π), sinh² q = 2 C n and use rapidity y. This
parametrises the same ideal states and stress as the planar shock
calculation, here allowing the state to vary in time and space.

### `PhyslibElectromagnetism.Curved.Fast.Law`

Isentropic gas constant K and signed magnetic flux per baryon k.

```lean
structure PhyslibElectromagnetism.Curved.Fast.Law : Type
```

Definition:

```lean
structure Law where
  K : ℝ
  k : ℝ
  positive : 0 < K
```

### `PhyslibElectromagnetism.Curved.Fast.scale`

Density scale 1/(2 C), incorporating thermal and magnetic pressure.

```lean
def PhyslibElectromagnetism.Curved.Fast.scale (L : PhyslibElectromagnetism.Curved.Fast.Law) : ℝ
```

Definition:

```lean
def scale (L : Law) := (2 * (L.K + magneticRatio L.k))⁻¹
```

### `PhyslibElectromagnetism.Curved.Fast.scale_pos`

The density scale is positive for every real magnetic strength.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.scale_pos (L : PhyslibElectromagnetism.Curved.Fast.Law) :
  0 < PhyslibElectromagnetism.Curved.Fast.scale L
```

### `PhyslibElectromagnetism.Curved.Fast.density`

Proper baryon density.

```lean
def PhyslibElectromagnetism.Curved.Fast.density (L : PhyslibElectromagnetism.Curved.Fast.Law) (q : ℝ) :
  ℝ
```

Definition:

```lean
def density (L : Law) (q : ℝ) := scale L * sinh q ^ 2
```

### `PhyslibElectromagnetism.Curved.Fast.state`

Ideal perpendicular state with positive pressure and future unit
velocity, parameterised by y and positive q.

```lean
def PhyslibElectromagnetism.Curved.Fast.state (L : PhyslibElectromagnetism.Curved.Fast.Law) (y q : ℝ)
  (hq : 0 < q) : PhyslibElectromagnetism.Curved.Shock.State
```

Definition:

```lean
def state (L : Law) (y q : ℝ) (hq : 0 < q) : State :=
  let n := density L q
  let p := L.K * n ^ 2
  have hn : 0 < n := mul_pos (scale_pos _) (sq_pos_of_pos (sinh_pos_iff.mpr hq))
  ⟨n, n+p, p, L.k*n, cosh y, sinh y, hn, mul_pos L.positive (sq_pos_of_pos hn),
    cosh_pos _, cosh_sq' _⟩
```

### `PhyslibElectromagnetism.Curved.Fast.pressure_eq`

The combined pressure is C n², or n sinh² q / 2.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.pressure_eq (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (y q : ℝ) (hq : 0 < q) :
  (PhyslibElectromagnetism.Curved.Fast.state L y q hq).pressure =
    PhyslibElectromagnetism.Curved.Fast.density L q * Real.sinh q ^ 2 / 2
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibElectromagnetism.Curved.Fast.enthalpy_eq`

The enthalpy per baryon equals cosh² q including magnetic inertia.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.enthalpy_eq (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (y q : ℝ) (hq : 0 < q) :
  (PhyslibElectromagnetism.Curved.Fast.state L y q hq).enthalpy = Real.cosh q ^ 2
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibElectromagnetism.Curved.Fast.stress_density`

Time row of the mixed total stress, complementing the spatial flux
already used in the weak planar shock equations.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.stress_density (S : PhyslibElectromagnetism.Curved.Shock.State)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  (S.stressCurrent j).density =
    if j = Sum.inl 0 then -(S.n * S.enthalpy * S.w ^ 2 - S.pressure)
    else if j = Sum.inr 0 then S.n * S.enthalpy * S.w * S.u else 0
```

### `PhyslibElectromagnetism.Curved.Fast.energy`

Energy density, mixed flux and longitudinal pressure in the lab frame.

```lean
def PhyslibElectromagnetism.Curved.Fast.energy (L : PhyslibElectromagnetism.Curved.Fast.Law) (y q : ℝ) :
  ℝ
```

Definition:

```lean
def energy (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * cosh y ^ 2 - density L q * sinh q ^ 2 / 2
```

### `PhyslibElectromagnetism.Curved.Fast.momentum`

Momentum density equals energy flux.

```lean
def PhyslibElectromagnetism.Curved.Fast.momentum (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (y q : ℝ) : ℝ
```

Definition:

```lean
def momentum (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * cosh y * sinh y
```

### `PhyslibElectromagnetism.Curved.Fast.normal`

Normal stress for a magnetic field transverse to the motion.

```lean
def PhyslibElectromagnetism.Curved.Fast.normal (L : PhyslibElectromagnetism.Curved.Fast.Law) (y q : ℝ) :
  ℝ
```

Definition:

```lean
def normal (L : Law) (y q : ℝ) :=
  density L q * cosh q ^ 2 * sinh y ^ 2 + density L q * sinh q ^ 2 / 2
```

### `PhyslibElectromagnetism.Curved.Fast.stress_eq`

Current identity for every lower index of the total stress.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.stress_eq (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (y q : ℝ) (hq : 0 < q) (j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Fast.state L y q hq).stressCurrent j =
    if j = Sum.inl 0 then
      { density := -PhyslibElectromagnetism.Curved.Fast.energy L y q,
        flux := -PhyslibElectromagnetism.Curved.Fast.momentum L y q }
    else
      if j = Sum.inr 0 then
        { density := PhyslibElectromagnetism.Curved.Fast.momentum L y q,
          flux := PhyslibElectromagnetism.Curved.Fast.normal L y q }
      else { density := 0, flux := 0 }
```

Hypotheses:

- `hq : 0 < q`
