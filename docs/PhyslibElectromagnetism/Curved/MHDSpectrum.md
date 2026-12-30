# Complete real characteristic basis in three spatial dimensions

Module `PhyslibElectromagnetism.Curved.MHDSpectrum`, source [`PhyslibElectromagnetism/Curved/MHDSpectrum.lean`](../../../PhyslibElectromagnetism/Curved/MHDSpectrum.lean).

Use the physical energy as an inner product. The flux operator is
self-adjoint in this geometry, so Mathlib's spectral theorem gives an
energy-orthonormal basis even at multiple eigenvalues. All eight speeds
are real and strictly subluminal. The symmetric extension includes the
stationary magnetic divergence degree of freedom.

### `PhyslibElectromagnetism.Curved.MHD.spectrum`

There is a complete real characteristic basis for every unit normal.
Normalisation is in the same physical energy for all directions, with
no singular denominators at parallel, transverse or zero magnetic field.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.spectrum (U : PhyslibElectromagnetism.Curved.MHD.Background)
  {n : PhyslibElectromagnetism.Curved.MHD.Vec} (hn : n ⬝ᵥ n = 1) :
  ∃ b σ,
    (∀ (i j : Fin 8),
        PhyslibElectromagnetism.Curved.MHD.energy U
            (PhyslibElectromagnetism.Curved.MHD.decode (b i))
            (PhyslibElectromagnetism.Curved.MHD.decode (b j)) =
          if i = j then 1 else 0) ∧
      ∀ (i : Fin 8),
        PhyslibElectromagnetism.Curved.MHD.Mode U n
            (PhyslibElectromagnetism.Curved.MHD.decode (b i)) (σ i) ∧
          |σ i| < 1
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`

### `PhyslibElectromagnetism.Curved.MHD.divergence`

Magnetic divergence symbol in direction n.

```lean
def PhyslibElectromagnetism.Curved.MHD.divergence (n : PhyslibElectromagnetism.Curved.MHD.Vec) :
  Module.Dual ℝ PhyslibElectromagnetism.Curved.MHD.Columns
```

Definition:

```lean
def divergence (n : Vec) : Module.Dual ℝ Columns where
  toFun u := n ⬝ᵥ u.2.2.1
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _
```

### `PhyslibElectromagnetism.Curved.MHD.Transverse`

The divergence-free state space at fixed spatial frequency.

```lean
abbrev PhyslibElectromagnetism.Curved.MHD.Transverse (n : PhyslibElectromagnetism.Curved.MHD.Vec) :
  Submodule ℝ PhyslibElectromagnetism.Curved.MHD.Columns
```

Definition:

```lean
abbrev Transverse (n : Vec) := LinearMap.ker (divergence n)
```

### `PhyslibElectromagnetism.Curved.MHD.rank`

The Gauss constraint removes exactly one degree of freedom at
each nonzero unit frequency.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.rank {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (hn : n ⬝ᵥ n = 1) : Module.finrank ℝ ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n) = 7
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`

### `PhyslibElectromagnetism.Curved.MHD.physical_spectrum`

A complete basis of seven *physical* waves at every unit frequency.
Gauss is enforced even on the stationary modes. In particular there is
no need to assume distinct roots or exclude degenerate directions.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.physical_spectrum
  (U : PhyslibElectromagnetism.Curved.MHD.Background) {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (hn : n ⬝ᵥ n = 1) :
  ∃ b σ,
    (∀ (i j : Fin 7),
        PhyslibElectromagnetism.Curved.MHD.energy U
            (PhyslibElectromagnetism.Curved.MHD.decode ↑(b i))
            (PhyslibElectromagnetism.Curved.MHD.decode ↑(b j)) =
          if i = j then 1 else 0) ∧
      ∀ (i : Fin 7),
        PhyslibElectromagnetism.Curved.MHD.Mode U n
            (PhyslibElectromagnetism.Curved.MHD.decode ↑(b i)) (σ i) ∧
          |σ i| < 1 ∧ n ⬝ᵥ (PhyslibElectromagnetism.Curved.MHD.decode ↑(b i)).b = 0
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`
