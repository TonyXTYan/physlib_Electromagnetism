# Characteristics of the frozen Einstein–ideal-magnetofluid blocks

Module `PhyslibElectromagnetism.Curved.MHDCoupled`, source [`PhyslibElectromagnetism/Curved/MHDCoupled.lean`](../../../PhyslibElectromagnetism/Curved/MHDCoupled.lean).

Use harmonic gauge at a comoving orthonormal frame. In the principal
system the metric derivatives have the same order as the fluid and
magnetic fields. Algebraic stress in Einstein's equations and connection
terms multiplying undifferentiated matter are lower order. Retain the
harmonic and magnetic constraints explicitly. This is a characteristic
calculation and does not solve the nonlinear gravitational Cauchy problem.

### `PhyslibElectromagnetism.Curved.MHD.covector`

A unit-spatial-frequency covector with phase speed σ.

```lean
def PhyslibElectromagnetism.Curved.MHD.covector (n : PhyslibElectromagnetism.Curved.MHD.Vec) (σ : ℝ) :
  PhyslibElectromagnetism.Curved.Form
```

Definition:

```lean
def covector (n : Vec) (σ : ℝ) : Form := Sum.elim (fun _ => -σ) n
```

### `PhyslibElectromagnetism.Curved.MHD.Coupled`

Principal equations for the nontrivial amplitudes of the two
frozen blocks, with both gauge and divergence constraints.

```lean
structure PhyslibElectromagnetism.Curved.MHD.Coupled (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec) (σ : ℝ) (H : PhyslibElectromagnetism.Curved.Tensor)
  (A : PhyslibElectromagnetism.Curved.MHD.Amplitude) : Prop
```

Definition:

```lean
structure Coupled (U : Background) (n : Vec) (σ : ℝ) (H : Tensor) (A : Amplitude) : Prop where
  unit : n ⬝ᵥ n = 1
  symmetry : ∀ i j, H i j = H j i
  harmonic : ∀ i, gauge (covector n σ) H i = 0
  gravity : ∀ i j, einstein (covector n σ) H i j = 0
  matter : Mode U n A σ
  gauss : n ⬝ᵥ A.b = 0
  nonzero : (∃ i j, H i j ≠ 0) ∨ Active A
```

### `PhyslibElectromagnetism.Curved.MHD.norm_covector`

Squared covector norm on an arbitrary unit direction.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.norm_covector {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (hn : n ⬝ᵥ n = 1) (σ : ℝ) :
  PhyslibElectromagnetism.Curved.MHD.normSq (PhyslibElectromagnetism.Curved.MHD.covector n σ) =
    1 - σ ^ 2
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`

### `PhyslibElectromagnetism.Curved.MHD.Coupled.light`

Every nonzero gravitational amplitude is lightlike.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Coupled.light {U : PhyslibElectromagnetism.Curved.MHD.Background}
  {n : PhyslibElectromagnetism.Curved.MHD.Vec} {σ : ℝ} {H : PhyslibElectromagnetism.Curved.Tensor}
  {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  (h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A) (hh : ∃ i j, H i j ≠ 0) : |σ| = 1
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A`
- `hh : ∃ i j, H i j ≠ 0`

### `PhyslibElectromagnetism.Curved.MHD.Coupled.separation`

The harmonic metric and material characteristics separate strictly.
This also proves the universal speed bound in the degenerate field
orientations without division by the normal magnetic component.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Coupled.separation
  {U : PhyslibElectromagnetism.Curved.MHD.Background} {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  {σ : ℝ} {H : PhyslibElectromagnetism.Curved.Tensor}
  {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  (h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A) :
  |σ| = 1 ∧ ¬PhyslibElectromagnetism.Curved.MHD.Active A ∨
    |σ| < 1 ∧ ∀ (i j : PhyslibElectromagnetism.Curved.Idx), H i j = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A`

### `PhyslibElectromagnetism.Curved.MHD.Coupled.causal`

The coupled system has no superluminal real characteristic.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Coupled.causal
  {U : PhyslibElectromagnetism.Curved.MHD.Background} {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  {σ : ℝ} {H : PhyslibElectromagnetism.Curved.Tensor}
  {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  (h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A) : |σ| ≤ 1
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Coupled U n σ H A`

### `PhyslibElectromagnetism.Curved.MHD.entropy_mode`

A pure entropy mode is stationary in the comoving frame.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.entropy_mode {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (U : PhyslibElectromagnetism.Curved.MHD.Background) (hn : n ⬝ᵥ n = 1) :
  PhyslibElectromagnetism.Curved.MHD.Coupled U n 0 0 { p := 0, v := 0, b := 0, s := 1 }
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`

### `PhyslibElectromagnetism.Curved.MHD.alfven`

Alfvén propagation along a nonzero magnetic field. Both signs
of the speed σ satisfying the displayed dispersion law are allowed.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.alfven {U : PhyslibElectromagnetism.Curved.MHD.Background}
  {σ B : ℝ} (hB : U.B = ![B, 0, 0]) (hs : σ ≠ 0)
  (hd : σ ^ 2 * (4 * Real.pi * U.w + B ^ 2) = B ^ 2) :
  PhyslibElectromagnetism.Curved.MHD.Coupled U ![1, 0, 0] σ 0
    { p := 0, v := ![0, 1, 0], b := ![0, -B / σ, 0], s := 0 }
```

Hypotheses:

- `hB : U.B = ![B, 0, 0]`
- `hs : σ ≠ 0`
- `hd : σ ^ 2 * (4 * Real.pi * U.w + B ^ 2) = B ^ 2`

### `PhyslibElectromagnetism.Curved.MHD.alfven_example`

Concrete magnetised gas with positive density and pressure, carrying
a transverse Alfvén wave at half light speed.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.alfven_example :
  ∃ U A, PhyslibElectromagnetism.Curved.MHD.Coupled U ![1, 0, 0] (1 / 2) 0 A ∧ A.b ≠ 0
```

### `PhyslibElectromagnetism.Curved.MHD.plus`

Transverse traceless plus polarisation along the first spatial axis.

```lean
def PhyslibElectromagnetism.Curved.MHD.plus (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def plus (i j : Idx) : ℝ :=
  if i = space 1 ∧ j = space 1 then 1 else if i = space 2 ∧ j = space 2 then -1 else 0
```

### `PhyslibElectromagnetism.Curved.MHD.gravitational_wave`

Both signs of light speed are attained by nonzero harmonic metric
amplitudes, on arbitrary magnetised backgrounds.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.gravitational_wave {σ : ℝ}
  (U : PhyslibElectromagnetism.Curved.MHD.Background) (hs : σ ^ 2 = 1) :
  PhyslibElectromagnetism.Curved.MHD.Coupled U ![1, 0, 0] σ PhyslibElectromagnetism.Curved.MHD.plus
    { p := 0, v := 0, b := 0, s := 0 }
```

Hypotheses:

- `hs : σ ^ 2 = 1`
