# Forward angular spectra and the paraxial approximation

Module `PhyslibElectromagnetism.Optics.Paraxial`, source [`PhyslibElectromagnetism/Optics/Paraxial.lean`](../../../PhyslibElectromagnetism/Optics/Paraxial.lean).

Use exp(i K·x − i ω t) and a homogeneous, lossless medium. The axial wave
number z is nonnegative, p is the squared transverse wave number and k > 0
is the bulk wave number, all wave numbers in rad/m. L is a distance in m.
The finite spectrum is one scalar field component in a periodic sampled
representation. Only occupied bins must be propagating. No quadrature,
aliasing or evanescent-tail estimate is included.

### `PhyslibElectromagnetism.Paraxial.defect`

The quadratic approximation overestimates the axial wave number.
The exact remainder includes grazing incidence (z = 0) and vanishes
at normal incidence (p = 0).

```lean
theorem PhyslibElectromagnetism.Paraxial.defect {p k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
  (h : p + z ^ 2 = k ^ 2) : k - p / (2 * k) - z = p ^ 2 / (2 * k * (k + z) ^ 2)
```

Hypotheses:

- `hk : 0 < k`
- `hz : 0 ≤ z`
- `h : p + z ^ 2 = k ^ 2`

### `PhyslibElectromagnetism.Paraxial.phase_error`

A forward propagating component accumulates at most L p²/(2 k³)
absolute complex amplitude error per unit incident amplitude.

```lean
theorem PhyslibElectromagnetism.Paraxial.phase_error {p k z L : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
  (h : p + z ^ 2 = k ^ 2) (hl : 0 ≤ L) :
  ‖Complex.exp (Complex.I * ↑(L * (k - p / (2 * k)))) - Complex.exp (Complex.I * ↑(L * z))‖ ≤
    L * p ^ 2 / (2 * k ^ 3)
```

Hypotheses:

- `hk : 0 < k`
- `hz : 0 ≤ z`
- `h : p + z ^ 2 = k ^ 2`
- `hl : 0 ≤ L`

### `PhyslibElectromagnetism.Paraxial.propagation_error`

In a band p ≤ P the squared sample error is at most the squared
worst phase error times the input energy. This uses the library DFT
normalisation on both sides. For example a single on-axis bin has P = 0.

```lean
theorem PhyslibElectromagnetism.Paraxial.propagation_error {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
  (p z : ZMod N → ℝ) {P k L : ℝ} (hk : 0 < k) (hl : 0 ≤ L)
  (band : ∀ (j : ZMod N), ZMod.dft f j ≠ 0 → 0 ≤ p j ∧ p j ≤ P ∧ 0 ≤ z j ∧ p j + z j ^ 2 = k ^ 2) :
  have exactH := fun j => Complex.exp (Complex.I * ↑(L * z j));
  have approxH := fun j => Complex.exp (Complex.I * ↑(L * (k - p j / (2 * k))));
  ∑ i,
      ‖(PhyslibElectromagnetism.Spectrum.propagate approxH f -
              PhyslibElectromagnetism.Spectrum.propagate exactH f)
            i‖ ^
        2 ≤
    (L * P ^ 2 / (2 * k ^ 3)) ^ 2 * ∑ i, ‖f i‖ ^ 2
```

Hypotheses:

- `[NeZero N]`
- `hk : 0 < k`
- `hl : 0 ≤ L`
- `band : ∀ (j : ZMod N), ZMod.dft f j ≠ 0 → 0 ≤ p j ∧ p j ≤ P ∧ 0 ≤ z j ∧ p j + z j ^ 2 = k ^ 2`

### `PhyslibElectromagnetism.Paraxial.plane`

First spatial derivatives of the sine quadrature of a plane wave at
one point. This is the local ansatz B = A₀ sin(K·x), A = A₀ cos(K·x)
with arbitrary origin of phase. No direction or polarisation is fixed.

```lean
def PhyslibElectromagnetism.Paraxial.plane (K : Fin 3 → ℝ) (A B : Space → EuclideanSpace ℝ (Fin 3))
  (x : Space) : Prop
```

Definition:

```lean
def plane (K : Fin 3 → ℝ) (A B : Field) (x : Space 3) : Prop :=
  ∀ i j, Space.deriv j (fun y => B y i) x = K j * A x i
```

### `PhyslibElectromagnetism.Paraxial.dispersion`

Derive the dispersion relation used in the spectral error bound
from the two 3D curl laws and electric Gauss law. Choose a point and
phase at which the real electric quadrature is nonzero.

```lean
theorem PhyslibElectromagnetism.Paraxial.dispersion {ε μ ω : ℝ} {A B C D : Space → EuclideanSpace ℝ (Fin 3)}
  {K : Fin 3 → ℝ} {x : Space} (hw : ω ≠ 0)
  (h :
    PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
      (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x)
  (he : PhyslibElectromagnetism.Paraxial.plane K A B x)
  (hm : PhyslibElectromagnetism.Paraxial.plane K C D x) (ha : A x ≠ 0) :
  K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 = ε * μ * ω ^ 2
```

Hypotheses:

- `hw : ω ≠ 0`
- `h : PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B) (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x`
- `he : PhyslibElectromagnetism.Paraxial.plane K A B x`
- `hm : PhyslibElectromagnetism.Paraxial.plane K C D x`
- `ha : A x ≠ 0`

### `PhyslibElectromagnetism.Paraxial.maxwell_error`

End-to-end estimate for a finite angular spectrum. At each occupied
bin assume a nonzero local plane-wave solution of the full Maxwell laws
with the specified wave vector and common frequency. P bounds the
squared transverse wave number. Each polarisation component uses the
same propagation phase.

```lean
theorem PhyslibElectromagnetism.Paraxial.maxwell_error {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
  (K : ZMod N → Fin 3 → ℝ) {ε μ ω P k L : ℝ} (hw : ω ≠ 0) (hk : 0 < k)
  (hbulk : k ^ 2 = ε * μ * ω ^ 2) (hl : 0 ≤ L)
  (band :
    ∀ (j : ZMod N),
      ZMod.dft f j ≠ 0 →
        K j 0 ^ 2 + K j 1 ^ 2 ≤ P ∧
          0 ≤ K j 2 ∧
            ∃ A B C D x,
              PhyslibElectromagnetism.Maxwell3D.laws ε μ
                  (PhyslibElectromagnetism.Maxwell3D.instant ω A B)
                  (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x ∧
                PhyslibElectromagnetism.Paraxial.plane (K j) A B x ∧
                  PhyslibElectromagnetism.Paraxial.plane (K j) C D x ∧ A x ≠ 0) :
  have p := fun j => K j 0 ^ 2 + K j 1 ^ 2;
  have exactH := fun j => Complex.exp (Complex.I * ↑(L * K j 2));
  have approxH := fun j => Complex.exp (Complex.I * ↑(L * (k - p j / (2 * k))));
  ∑ i,
      ‖(PhyslibElectromagnetism.Spectrum.propagate approxH f -
              PhyslibElectromagnetism.Spectrum.propagate exactH f)
            i‖ ^
        2 ≤
    (L * P ^ 2 / (2 * k ^ 3)) ^ 2 * ∑ i, ‖f i‖ ^ 2
```

Hypotheses:

- `[NeZero N]`
- `hw : ω ≠ 0`
- `hk : 0 < k`
- `hbulk : k ^ 2 = ε * μ * ω ^ 2`
- `hl : 0 ≤ L`
- `band : ∀ (j : ZMod N), ZMod.dft f j ≠ 0 → K j 0 ^ 2 + K j 1 ^ 2 ≤ P ∧ 0 ≤ K j 2 ∧ ∃ A B C D x, PhyslibElectromagnetism.Maxwell3D.laws ε μ (PhyslibElectromagnetism.Maxwell3D.instant ω A B) (PhyslibElectromagnetism.Maxwell3D.instant ω C D) x ∧ PhyslibElectromagnetism.Paraxial.plane (K j) A B x ∧ PhyslibElectromagnetism.Paraxial.plane (K j) C D x ∧ A x ≠ 0`
