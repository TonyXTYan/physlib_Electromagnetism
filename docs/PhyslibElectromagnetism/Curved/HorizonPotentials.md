# Two local potentials at a simple Kerr–Newman horizon

Module `PhyslibElectromagnetism.Curved.HorizonPotentials`, source [`PhyslibElectromagnetism/Curved/HorizonPotentials.lean`](../../../PhyslibElectromagnetism/Curved/HorizonPotentials.lean).

Take the curl of each regular potential directly in (V,U,u,φ).
All differentiation is at the given point. Only the simple-root
factor and the ring denominator are cancelled. The magnetic
potential is local to the latitude chart.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magneticGauge`

Local potential for the dual two-form, in the signed orientation.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magneticGauge (M a Q h : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def magneticGauge (M a Q h : ℝ) (x : SpaceTime 3) (i : Idx) :=
  let r := radius h x
  if i = V₀ then Q*a*x U₁*(r+h)*x Z₂/((h-M)*scale a h x)
  else if i = P₃ then Q*(r^2+a^2)*x Z₂/scale a h x else 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.electric_curl`

The electric potential has the required principal profiles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.electric_curl {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Kruskal.gaugeField M a Q h)
      x =
    PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x
      (PhyslibElectromagnetism.Curved.Rotating.electric a Q
        (PhyslibElectromagnetism.Curved.Kruskal.radius h x) (x.val 3 (Sum.inr 1)))
      (PhyslibElectromagnetism.Curved.Rotating.magnetic a Q
        (PhyslibElectromagnetism.Curved.Kruskal.radius h x) (x.val 3 (Sum.inr 1)))
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magnetic_curl`

The magnetic potential has the required principal profiles.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magnetic_curl {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  PhyslibElectromagnetism.Curved.field
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.magneticGauge M a Q h) x =
    PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x
      (PhyslibElectromagnetism.Curved.Rotating.magnetic a Q
        (PhyslibElectromagnetism.Curved.Kruskal.radius h x) (x.val 3 (Sum.inr 1)))
      (-PhyslibElectromagnetism.Curved.Rotating.electric a Q
          (PhyslibElectromagnetism.Curved.Kruskal.radius h x) (x.val 3 (Sum.inr 1)))
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
