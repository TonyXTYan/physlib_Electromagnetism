# First variations of the physical ideal magnetofluid currents

Module `PhyslibElectromagnetism.Curved.MHDVariation`, source [`PhyslibElectromagnetism/Curved/MHDVariation.lean`](../../../PhyslibElectromagnetism/Curved/MHDVariation.lean).

Differentiate along arbitrary smooth paths through a comoving state.
The Lorentz-factor and enthalpy derivatives drop out of the momentum
variation there. In the momentum flux the divergence of the perturbed
magnetic field appears explicitly. The magnetic Gauss constraint
eliminates just this term.

### `PhyslibElectromagnetism.Curved.MHD.inertia`

Inertia tensor acting on a velocity increment at rest.

```lean
def PhyslibElectromagnetism.Curved.MHD.inertia (w : ℝ) (B v : PhyslibElectromagnetism.Curved.MHD.Vec)
  (j : Fin 3) : ℝ
```

Definition:

```lean
def inertia (w : ℝ) (B v : Vec) (j : Fin 3) :=
  w * v j + ((B ⨯₃ v) ⨯₃ B) j / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.force`

Pressure and magnetic force symbol on the Gauss constraint.

```lean
def PhyslibElectromagnetism.Curved.MHD.force (B n : PhyslibElectromagnetism.Curved.MHD.Vec) (p : ℝ)
  (b : PhyslibElectromagnetism.Curved.MHD.Vec) (j : Fin 3) : ℝ
```

Definition:

```lean
def force (B n : Vec) (p : ℝ) (b : Vec) (j : Fin 3) :=
  p * n j + ((B ⬝ᵥ b) * n j - (B ⬝ᵥ n) * b j) / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.tension`

Component derivative of the spatial stress.

```lean
def PhyslibElectromagnetism.Curved.MHD.tension (B : PhyslibElectromagnetism.Curved.MHD.Vec) (p : ℝ)
  (b : PhyslibElectromagnetism.Curved.MHD.Vec) (i j : Fin 3) : ℝ
```

Definition:

```lean
def tension (B : Vec) (p : ℝ) (b : Vec) (i j : Fin 3) :=
  (if i = j then p + (B ⬝ᵥ b) / (4*π) else 0) -
    (b i * B j + B i * b j) / (4*π)
```

### `PhyslibElectromagnetism.Curved.MHD.force_eq`

The longitudinal piece discarded in the constrained force symbol
is exactly proportional to magnetic divergence.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.force_eq (B n : PhyslibElectromagnetism.Curved.MHD.Vec) (p : ℝ)
  (b : PhyslibElectromagnetism.Curved.MHD.Vec) (j : Fin 3) :
  ∑ i, n i * PhyslibElectromagnetism.Curved.MHD.tension B p b i j =
    PhyslibElectromagnetism.Curved.MHD.force B n p b j - n ⬝ᵥ b * B j / (4 * Real.pi)
```

### `PhyslibElectromagnetism.Curved.MHD.momentum_rate`

Differentiating the exact ideal momentum density yields magnetic
inertia. No assumption on the path derivatives of e, p or W is needed
beyond their existence.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.momentum_rate {s a c : ℝ}
  {v : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec} {V : PhyslibElectromagnetism.Curved.MHD.Vec}
  {e p W : ℝ → ℝ} {B : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec}
  {b : PhyslibElectromagnetism.Curved.MHD.Vec} {d : ℝ} (he : HasDerivAt e a s)
  (hp : HasDerivAt p c s) (hw : HasDerivAt W d s) (hv : HasDerivAt v V s) (hb : HasDerivAt B b s)
  (hW : W s = 1) (hV : v s = 0) (j : Fin 3) :
  HasDerivAt
    (fun r =>
      -PhyslibElectromagnetism.Curved.MHD.total (e r) (p r) (W r) (v r) ((crossProduct (B r)) (v r))
          (B r) PhyslibElectromagnetism.Curved.Slice.time
          (PhyslibElectromagnetism.Curved.Slice.space j))
    (PhyslibElectromagnetism.Curved.MHD.inertia (e s + p s) (B s) V j) s
```

Hypotheses:

- `he : HasDerivAt e a s`
- `hp : HasDerivAt p c s`
- `hw : HasDerivAt W d s`
- `hv : HasDerivAt v V s`
- `hb : HasDerivAt B b s`
- `hW : W s = 1`
- `hV : v s = 0`

### `PhyslibElectromagnetism.Curved.MHD.flux_rate`

Differentiating the full spatial stress at rest preserves magnetic
pressure and both variations of the tension term.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.flux_rate {s a c : ℝ}
  {v : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec} {V : PhyslibElectromagnetism.Curved.MHD.Vec}
  {e p W : ℝ → ℝ} {B : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec}
  {b : PhyslibElectromagnetism.Curved.MHD.Vec} {d : ℝ} (he : HasDerivAt e a s)
  (hp : HasDerivAt p c s) (hw : HasDerivAt W d s) (hv : HasDerivAt v V s) (hb : HasDerivAt B b s)
  (hV : v s = 0) (i j : Fin 3) :
  HasDerivAt
    (fun r =>
      PhyslibElectromagnetism.Curved.MHD.total (e r) (p r) (W r) (v r) ((crossProduct (B r)) (v r))
        (B r) (PhyslibElectromagnetism.Curved.Slice.space i)
        (PhyslibElectromagnetism.Curved.Slice.space j))
    (PhyslibElectromagnetism.Curved.MHD.tension (B s) c b i j) s
```

Hypotheses:

- `he : HasDerivAt e a s`
- `hp : HasDerivAt p c s`
- `hw : HasDerivAt W d s`
- `hv : HasDerivAt v V s`
- `hb : HasDerivAt B b s`
- `hV : v s = 0`

### `PhyslibElectromagnetism.Curved.MHD.induction_rate`

First variation of the exact induction flux at rest.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.induction_rate {s : ℝ}
  {v : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec} {V : PhyslibElectromagnetism.Curved.MHD.Vec}
  {B : ℝ → PhyslibElectromagnetism.Curved.MHD.Vec} {b : PhyslibElectromagnetism.Curved.MHD.Vec}
  (hv : HasDerivAt v V s) (hb : HasDerivAt B b s) (hV : v s = 0)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec) (j : Fin 3) :
  HasDerivAt (fun r => PhyslibElectromagnetism.Curved.MHD.induction n (v r) (B r) j)
    (PhyslibElectromagnetism.Curved.MHD.induction n V (B s) j) s
```

Hypotheses:

- `hv : HasDerivAt v V s`
- `hb : HasDerivAt B b s`
- `hV : v s = 0`
