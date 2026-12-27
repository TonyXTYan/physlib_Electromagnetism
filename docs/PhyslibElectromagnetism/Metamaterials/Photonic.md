# Time reversal and energy in a dielectric Bloch expansion

Module `PhyslibElectromagnetism.Metamaterials.Photonic`, source [`PhyslibElectromagnetism/Metamaterials/Photonic.lean`](../../../PhyslibElectromagnetism/Metamaterials/Photonic.lean).

Take a real positive periodic relative permittivity, unit relative
permeability, invariance along z and exp(+iωt). Each basis function is
exp(−i(k+G)·r) with x,y the components of k+G in units 2π/a for period
a in metres. The dimensionless eigenvalue is λ = (a f / c)².

For TE use longitudinal H and the dot-product stiffness below with the
convolution matrix of 1/ε. For TM use longitudinal E, the identity in
the stiffness and the convolution matrix of ε on the right. A real
material gives conjugate Fourier coefficients at opposite reciprocal
vectors even when its geometry has no inversion symmetry. These results
apply to a finite reciprocal set closed under inversion.

### `PhyslibElectromagnetism.Photonic.applyCell`

Multiplication by a periodic coefficient in the retained Fourier basis.

```lean
def PhyslibElectromagnetism.Photonic.applyCell.{u_1} {ι : Type u_1} [Fintype ι] (A : ι → ι → ℂ)
  (v : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
def applyCell (A : ι → ι → ℂ) (v : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, A i j * v j
```

### `PhyslibElectromagnetism.Photonic.stiffness`

Weak-form stiffness with dimensionless shifted wavevector components.

```lean
def PhyslibElectromagnetism.Photonic.stiffness.{u_1} {ι : Type u_1} (A : ι → ι → ℂ) (x y : ι → ℝ)
  (i j : ι) : ℂ
```

Definition:

```lean
def stiffness (A : ι → ι → ℂ) (x y : ι → ℝ) (i j : ι) : ℂ :=
  ((x i*x j + y i*y j : ℝ) : ℂ) * A i j
```

### `PhyslibElectromagnetism.Photonic.mode`

A nonzero mode of the finite Maxwell pencil.

```lean
def PhyslibElectromagnetism.Photonic.mode.{u_1} {ι : Type u_1} [Fintype ι] (A B : ι → ι → ℂ)
  (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ) : Prop
```

Definition:

```lean
def mode (A B : ι → ι → ℂ) (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ i, applyCell (stiffness A x y) v i = (lam : ℂ) * applyCell B v i
```

### `PhyslibElectromagnetism.Photonic.reverse_mode`

Reversing k and G and conjugating the amplitudes preserves a TE or
TM eigenvalue. The permutation s pairs opposite reciprocal vectors.
Both shifted components at −k are minus those of the paired basis at k.

```lean
theorem PhyslibElectromagnetism.Photonic.reverse_mode.{u_1} {ι : Type u_1} [Fintype ι] (s : ι ≃ ι)
  (A B : ι → ι → ℂ) (hA : ∀ (i j : ι), A (s i) (s j) = (starRingEnd ℂ) (A i j))
  (hB : ∀ (i j : ι), B (s i) (s j) = (starRingEnd ℂ) (B i j)) (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ)
  (hv : PhyslibElectromagnetism.Photonic.mode A B x y lam v) :
  PhyslibElectromagnetism.Photonic.mode A B (fun i => -x (s i)) (fun i => -y (s i)) lam fun i =>
    (starRingEnd ℂ) (v (s i))
```

Hypotheses:

- `hA : ∀ (i j : ι), A (s i) (s j) = (starRingEnd ℂ) (A i j)`
- `hB : ∀ (i j : ι), B (s i) (s j) = (starRingEnd ℂ) (B i j)`
- `hv : PhyslibElectromagnetism.Photonic.mode A B x y lam v`

### `PhyslibElectromagnetism.Photonic.positiveCell`

A strictly positive cell form on retained fields, as obtained by
integrating ε or 1/ε times the squared magnitude of a Fourier sum.

```lean
def PhyslibElectromagnetism.Photonic.positiveCell.{u_1} {ι : Type u_1} [Fintype ι] (A : ι → ι → ℂ) :
  Prop
```

Definition:

```lean
def positiveCell (A : ι → ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, v ≠ 0 → 0 < ∑ i, (conj (v i) * applyCell A v i).re
```

### `PhyslibElectromagnetism.Photonic.gradient_energy`

The two gradient energies add to the stiffness form.

```lean
theorem PhyslibElectromagnetism.Photonic.gradient_energy.{u_1} {ι : Type u_1} [Fintype ι] (A : ι → ι → ℂ)
  (x y : ι → ℝ) (v : ι → ℂ) :
  have u := fun i => ↑(x i) * v i;
  have w := fun i => ↑(y i) * v i;
  ∑ i,
      ((starRingEnd ℂ) (v i) *
          PhyslibElectromagnetism.Photonic.applyCell
            (PhyslibElectromagnetism.Photonic.stiffness A x y) v i).re =
    ∑ i, ((starRingEnd ℂ) (u i) * PhyslibElectromagnetism.Photonic.applyCell A u i).re +
      ∑ i, ((starRingEnd ℂ) (w i) * PhyslibElectromagnetism.Photonic.applyCell A w i).re
```

### `PhyslibElectromagnetism.Photonic.frequency_nonneg`

Positive cell forms force a nonnegative squared frequency. A shifted
wavevector may vanish at Γ, so zero is allowed.

```lean
theorem PhyslibElectromagnetism.Photonic.frequency_nonneg.{u_1} {ι : Type u_1} [Fintype ι] (A B : ι → ι → ℂ)
  (hA : PhyslibElectromagnetism.Photonic.positiveCell A)
  (hB : PhyslibElectromagnetism.Photonic.positiveCell B) (x y : ι → ℝ) (lam : ℝ) (v : ι → ℂ)
  (hv : PhyslibElectromagnetism.Photonic.mode A B x y lam v) : 0 ≤ lam
```

Hypotheses:

- `hA : PhyslibElectromagnetism.Photonic.positiveCell A`
- `hB : PhyslibElectromagnetism.Photonic.positiveCell B`
- `hv : PhyslibElectromagnetism.Photonic.mode A B x y lam v`
