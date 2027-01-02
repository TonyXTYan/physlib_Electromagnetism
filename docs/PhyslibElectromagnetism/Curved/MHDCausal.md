# Causality of the three-dimensional principal system

Module `PhyslibElectromagnetism.Curved.MHDCausal`, source [`PhyslibElectromagnetism/Curved/MHDCausal.lean`](../../../PhyslibElectromagnetism/Curved/MHDCausal.lean).

Complete squares in the symmetrised energy current on both sides
of the light cone. This works in all orientations, including field
directions parallel and transverse to the spatial normal, without
selecting a basis of characteristic eigenvectors.

### `PhyslibElectromagnetism.Curved.MHD.energy_pos`

Positive definiteness of the symmetrised time form.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.energy_pos {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (ha : PhyslibElectromagnetism.Curved.MHD.Active A) :
  0 < PhyslibElectromagnetism.Curved.MHD.energy U A A
```

Hypotheses:

- `ha : PhyslibElectromagnetism.Curved.MHD.Active A`

### `PhyslibElectromagnetism.Curved.MHD.timelike`

The symmetrised current is strictly timelike for every nonzero
perturbation and every unit spatial direction.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.timelike {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  {A : PhyslibElectromagnetism.Curved.MHD.Amplitude}
  (U : PhyslibElectromagnetism.Curved.MHD.Background) (hn : n ⬝ᵥ n = 1)
  (ha : PhyslibElectromagnetism.Curved.MHD.Active A) :
  |PhyslibElectromagnetism.Curved.MHD.transport U n A A| <
    PhyslibElectromagnetism.Curved.MHD.energy U A A
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`
- `ha : PhyslibElectromagnetism.Curved.MHD.Active A`

### `PhyslibElectromagnetism.Curved.MHD.Mode.subluminal`

Every real characteristic mode of this constrained rest-frame
system is strictly subluminal, including the entropy and Alfvén sectors.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.Mode.subluminal
  {U : PhyslibElectromagnetism.Curved.MHD.Background} {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  {A : PhyslibElectromagnetism.Curved.MHD.Amplitude} {σ : ℝ}
  (h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ) (hn : n ⬝ᵥ n = 1)
  (ha : PhyslibElectromagnetism.Curved.MHD.Active A) : |σ| < 1
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.MHD.Mode U n A σ`
- `hn : n ⬝ᵥ n = 1`
- `ha : PhyslibElectromagnetism.Curved.MHD.Active A`
