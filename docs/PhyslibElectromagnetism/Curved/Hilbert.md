# Metric variation of the field action

Module `PhyslibElectromagnetism.Curved.Hilbert`, source [`PhyslibElectromagnetism/Curved/Hilbert.lean`](../../../PhyslibElectromagnetism/Curved/Hilbert.lean).

At a fixed event perturb the inverse metric by s v ⊗ v. These tests
determine a symmetric bilinear form by polarisation. The determinant lemma
computes the variation of the volume, so no variation of the determinant
or stress formula is assumed. Index positions and normalisation agree
with the Einstein equation in `Curved.EinsteinMaxwell`.

### `PhyslibElectromagnetism.Curved.quadratic`

Test a covariant tensor on two copies of the same vector.

```lean
def PhyslibElectromagnetism.Curved.quadratic (v : PhyslibElectromagnetism.Curved.Form)
  (g : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def quadratic (v : Form) (g : Tensor) : ℝ := ∑ i, ∑ j, v i * v j * g i j
```

### `PhyslibElectromagnetism.Curved.measureFactor`

Volume factor in terms of the determinant of the *inverse* metric.

```lean
def PhyslibElectromagnetism.Curved.measureFactor (B : PhyslibElectromagnetism.Curved.Tensor) : ℝ
```

Definition:

```lean
def measureFactor (B : Tensor) : ℝ := (Real.sqrt (-(Matrix.of B).det))⁻¹
```

### `PhyslibElectromagnetism.Curved.covariant`

Recover the covariant components by matrix inversion.

```lean
def PhyslibElectromagnetism.Curved.covariant (B : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def covariant (B : Tensor) (i j : Idx) : ℝ :=
  ((Matrix.of B)⁻¹ : Matrix Idx Idx ℝ) i j
```

### `PhyslibElectromagnetism.Curved.hilbert_stress`

The metric derivative of the source-free Lagrangian density is
−√(−g) Tᵢⱼ vⁱvʲ/2 for every inverse-metric direction v ⊗ v. The
two-form is held fixed. Negative inverse determinant suffices.

```lean
theorem PhyslibElectromagnetism.Curved.hilbert_stress (B F : PhyslibElectromagnetism.Curved.Tensor)
  (v : PhyslibElectromagnetism.Curved.Form) (h : (Matrix.of B).det < 0)
  (hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i) :
  HasDerivAt
    (fun s =>
      have Bs := fun i j => B i j + s * (v i * v j);
      PhyslibElectromagnetism.Curved.lagrangian (PhyslibElectromagnetism.Curved.measureFactor Bs) Bs
        F 0)
    (-PhyslibElectromagnetism.Curved.measureFactor B / 2 *
      PhyslibElectromagnetism.Curved.quadratic v
        (PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.covariant B) B F))
    0
```

Hypotheses:

- `h : (Matrix.of B).det < 0`
- `hF : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F i j = -F j i`
