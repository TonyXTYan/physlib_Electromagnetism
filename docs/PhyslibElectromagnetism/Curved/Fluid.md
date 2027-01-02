# Ideal magnetofluid stress and energy exchange

Module `PhyslibElectromagnetism.Curved.Fluid`, source [`PhyslibElectromagnetism/Curved/Fluid.lean`](../../../PhyslibElectromagnetism/Curved/Fluid.lean).

The perfect-fluid constitutive law is an input. At one event in a
comoving orthonormal frame the ideal condition eliminates the electric
field. The stress then follows by contraction, including tension along
the magnetic field. In a general chart a separate balance theorem
couples the field and material currents in any cyclic coordinate.

### `PhyslibElectromagnetism.Curved.Fluid.eta`

Orthonormal metric and inverse in the comoving frame.

```lean
def PhyslibElectromagnetism.Curved.Fluid.eta (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def eta (i j : Idx) : ℝ := if i = j then (if i = time then -1 else 1) else 0
```

### `PhyslibElectromagnetism.Curved.Fluid.rest`

Rest four-velocity in that frame.

```lean
def PhyslibElectromagnetism.Curved.Fluid.rest (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def rest (i : Idx) : ℝ := if i = time then 1 else 0
```

### `PhyslibElectromagnetism.Curved.Fluid.perfect`

Perfect fluid with total proper energy density e, pressure p and
covariant unit velocity components u.

```lean
def PhyslibElectromagnetism.Curved.Fluid.perfect (g : PhyslibElectromagnetism.Curved.Tensor)
  (u : PhyslibElectromagnetism.Curved.Form) (e p : ℝ) (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def perfect (g : Tensor) (u : Form) (e p : ℝ) (i j : Idx) : ℝ :=
  (e + p) * u i * u j + p * g i j
```

### `PhyslibElectromagnetism.Curved.Fluid.magnetic`

Magnetic four-vector components in the rest frame, in Gaussian units.

```lean
def PhyslibElectromagnetism.Curved.Fluid.magnetic (F : PhyslibElectromagnetism.Curved.Tensor) :
  PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def magnetic (F : Tensor) : Form := Sum.elim (fun _ => 0) (b F)
```

### `PhyslibElectromagnetism.Curved.Fluid.strength`

Squared magnetic strength in the fluid rest frame.

```lean
def PhyslibElectromagnetism.Curved.Fluid.strength (F : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def strength (F : Tensor) : ℝ := ∑ i, b F i ^ 2
```

### `PhyslibElectromagnetism.Curved.Fluid.ideal_stress`

Ideal relativistic MHD stress in an orthonormal comoving frame,
for an antisymmetric field obeying perfect conductivity. The material
pressure acquires B²/(8π), the enthalpy density acquires B²/(4π), and
the field contributes a directional tension. No equation of state is used.

```lean
theorem PhyslibElectromagnetism.Curved.Fluid.ideal_stress (e p : ℝ)
  {F : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  (hi : PhyslibElectromagnetism.Curved.Plasma.force F PhyslibElectromagnetism.Curved.Fluid.rest = 0)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Fluid.perfect PhyslibElectromagnetism.Curved.Fluid.eta
        (-PhyslibElectromagnetism.Curved.Fluid.rest) e p i j +
      PhyslibElectromagnetism.Curved.stress PhyslibElectromagnetism.Curved.Fluid.eta
        PhyslibElectromagnetism.Curved.Fluid.eta F i j =
    (e + p + PhyslibElectromagnetism.Curved.Fluid.strength F / (4 * Real.pi)) *
            PhyslibElectromagnetism.Curved.Fluid.rest i *
          PhyslibElectromagnetism.Curved.Fluid.rest j +
        (p + PhyslibElectromagnetism.Curved.Fluid.strength F / (8 * Real.pi)) *
          PhyslibElectromagnetism.Curved.Fluid.eta i j -
      PhyslibElectromagnetism.Curved.Fluid.magnetic F i *
          PhyslibElectromagnetism.Curved.Fluid.magnetic F j /
        (4 * Real.pi)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hi : PhyslibElectromagnetism.Curved.Plasma.force F PhyslibElectromagnetism.Curved.Fluid.rest = 0`

### `PhyslibElectromagnetism.Curved.Fluid.no_heating`

Perfect conductivity precludes Joule heating in the fluid frame,
even if the fluid is accelerated by a nonzero Lorentz force.

```lean
theorem PhyslibElectromagnetism.Curved.Fluid.no_heating {F : PhyslibElectromagnetism.Curved.Tensor}
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i)
  {u : PhyslibElectromagnetism.Curved.Form}
  (hi : PhyslibElectromagnetism.Curved.Plasma.force F u = 0)
  (J : PhyslibElectromagnetism.Curved.Form) :
  ∑ i, u i * PhyslibElectromagnetism.Curved.Plasma.force F J i = 0
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
- `hi : PhyslibElectromagnetism.Curved.Plasma.force F u = 0`

### `PhyslibElectromagnetism.Curved.Fluid.exchange`

In a cyclic coordinate j, local conservation of combined stress is
equivalent to the Lorentz force law for the material stress density L.
Here Lⁱⱼ = 4π w Tⁱⱼ(matter). Stationarity supplies the field equation.
No constitutive restriction on the material is needed for this exchange.

```lean
theorem PhyslibElectromagnetism.Curved.Fluid.exchange {U : Set SpaceTime} {w : SpaceTime → ℝ}
  {gi L : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A J : SpaceTime → PhyslibElectromagnetism.Curved.Form} {x : SpaceTime}
  (h :
    PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (ha : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (hx : x ∈ U) (hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x)
  (j : PhyslibElectromagnetism.Curved.Idx) (dw : DifferentiableAt ℝ w x)
  (hw : SpaceTime.deriv j w x = 0)
  (dg : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => gi y a b) x)
  (hg : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv j (fun y => gi y a b) x = 0) :
  have F := PhyslibElectromagnetism.Curved.field A;
  have H := PhyslibElectromagnetism.Curved.flux w gi F;
  PhyslibElectromagnetism.Curved.divergence L x j +
        PhyslibElectromagnetism.Curved.divergence
          (fun y => PhyslibElectromagnetism.Curved.mixed (H y) (F y)) x j =
      0 ↔
    PhyslibElectromagnetism.Curved.divergence L x j =
      4 * Real.pi * w x * PhyslibElectromagnetism.Curved.Plasma.force (F x) (J x) j
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `ha : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`
- `dw : DifferentiableAt ℝ w x`
- `hw : SpaceTime.deriv j w x = 0`
- `dg : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => gi y a b) x`
- `hg : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv j (fun y => gi y a b) x = 0`
