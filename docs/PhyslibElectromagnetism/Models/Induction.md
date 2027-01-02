# Reciprocal inductive circuits

Module `PhyslibElectromagnetism.Models.Induction`, source [`PhyslibElectromagnetism/Models/Induction.lean`](../../../PhyslibElectromagnetism/Models/Induction.lean).

Fixed linear coils in the quasistatic regime. Currents enter the marked
terminals. L, K and signed M are in henries, resistances in ohms,
externally applied flux linkages in Wb turns, time in seconds.

### `PhyslibElectromagnetism.Induction.emf`

With Faraday's sign, the emf due to external linkage and the
neighbour's current is minus the derivative of their combined linkage.
Constant currents and a linear flux ramp are admissible.

```lean
theorem PhyslibElectromagnetism.Induction.emf (Φ i : ℝ → ℝ) (t M f j : ℝ) (h : HasDerivAt Φ f t)
  (hi : HasDerivAt i j t) : HasDerivAt (fun s => -(Φ s + M * i s)) (-(f + M * j)) t
```

Hypotheses:

- `h : HasDerivAt Φ f t`
- `hi : HasDerivAt i j t`

### `PhyslibElectromagnetism.Induction.energy`

Magnetic energy in joules of a reciprocal pair.

```lean
def PhyslibElectromagnetism.Induction.energy (L K M x y : ℝ) : ℝ
```

Definition:

```lean
def energy (L K M x y : ℝ) := (L*x^2+K*y^2)/2 + M*x*y
```

### `PhyslibElectromagnetism.Induction.positive`

Strictly subcritical mutual coupling gives positive stored energy
at every nonzero current pair, for example L = K = 2 and M = ±1.

```lean
theorem PhyslibElectromagnetism.Induction.positive (L K M x y : ℝ) (hl : 0 < L) (hm : M ^ 2 < L * K)
  (hne : x ≠ 0 ∨ y ≠ 0) : 0 < PhyslibElectromagnetism.Induction.energy L K M x y
```

Hypotheses:

- `hl : 0 < L`
- `hm : M ^ 2 < L * K`
- `hne : x ≠ 0 ∨ y ≠ 0`

### `PhyslibElectromagnetism.Induction.midpoint`

Integrate the two loop equations using midpoint currents. U,V are
applied volt-seconds minus the change in external linkage. The identity
splits input work into stored energy change and Joule heat. With zero
drive and nonnegative resistances and step, energy cannot increase.

```lean
theorem PhyslibElectromagnetism.Induction.midpoint (L K M R S dt U V x y X Y : ℝ)
  (h₁ : L * (X - x) + M * (Y - y) + dt * R * ((X + x) / 2) = U)
  (h₂ : M * (X - x) + K * (Y - y) + dt * S * ((Y + y) / 2) = V) :
  PhyslibElectromagnetism.Induction.energy L K M X Y -
        PhyslibElectromagnetism.Induction.energy L K M x y +
      dt * (R * ((X + x) / 2) ^ 2 + S * ((Y + y) / 2) ^ 2) =
    U * ((X + x) / 2) + V * ((Y + y) / 2)
```

Hypotheses:

- `h₁ : L * (X - x) + M * (Y - y) + dt * R * ((X + x) / 2) = U`
- `h₂ : M * (X - x) + K * (Y - y) + dt * S * ((Y + y) / 2) = V`
