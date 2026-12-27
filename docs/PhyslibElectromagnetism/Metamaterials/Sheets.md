# Work and passive bounds for tangential sheet transitions

Module `PhyslibElectromagnetism.Metamaterials.Sheets`, source [`PhyslibElectromagnetism/Metamaterials/Sheets.lean`](../../../PhyslibElectromagnetism/Metamaterials/Sheets.lean).

Take peak phasors exp(+iωt) with normal +z pointing from left to right.
Use the same tangential axes on both sides. Scale H to h = −Z₀ ẑ × H
in V/m, where Z₀ is the positive free-space impedance. A travelling
component has h = ±Y E with real positive dimensionless admittance Y.
The two polarisations give n = 2. Additional orthogonal propagating
channels can also be included. Fluxes below are 2Z₀ times the mean
normal power density in W/m².

A local sheet relates the jumps hL−hR, EL−ER to both averaged fields.
The jumps can mix polarisations and electric and magnetic responses.
The proof requires passivity for all averages and imposes neither
diagonality nor reciprocity.

### `PhyslibElectromagnetism.Sheets.flux`

Positive-direction power scale for a wave of tangential amplitude a.

```lean
def PhyslibElectromagnetism.Sheets.flux {n : ℕ} (Y : Fin n → ℝ) (a : Fin n → ℂ) : ℝ
```

Definition:

```lean
def flux (Y : Fin n → ℝ) (a : Fin n → ℂ) : ℝ :=
  ∑ j, Y j * Complex.normSq (a j)
```

### `PhyslibElectromagnetism.Sheets.work`

Real work pairing for averaged fields e,h and their dual jumps J,M.

```lean
def PhyslibElectromagnetism.Sheets.work {n : ℕ} (e h J M : Fin n → ℂ) : ℝ
```

Definition:

```lean
def work (e h J M : Fin n → ℂ) : ℝ :=
  ∑ j, (conj (e j) * J j + conj (h j) * M j).re
```

### `PhyslibElectromagnetism.Sheets.mean`

Average of two phasors.

```lean
def PhyslibElectromagnetism.Sheets.mean (a b : ℂ) : ℂ
```

Definition:

```lean
def mean (a b : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (a+b)
```

### `PhyslibElectromagnetism.Sheets.balance`

The electric and magnetic jumps perform exactly the missing flux
for arbitrary coherent inputs a,b and outgoing fields c,d.

```lean
theorem PhyslibElectromagnetism.Sheets.balance {n : ℕ} (Y Z : Fin n → ℝ) (a b c d : Fin n → ℂ) :
  have EL := fun j => a j + c j;
  have ER := fun j => d j + b j;
  have hL := fun j => ↑(Y j) * (a j - c j);
  have hR := fun j => ↑(Z j) * (d j - b j);
  PhyslibElectromagnetism.Sheets.work (fun j => PhyslibElectromagnetism.Sheets.mean (EL j) (ER j))
      (fun j => PhyslibElectromagnetism.Sheets.mean (hL j) (hR j)) (hL - hR) (EL - ER) =
    PhyslibElectromagnetism.Sheets.flux Y a + PhyslibElectromagnetism.Sheets.flux Z b -
      (PhyslibElectromagnetism.Sheets.flux Y c + PhyslibElectromagnetism.Sheets.flux Z d)
```

### `PhyslibElectromagnetism.Sheets.contraction`

A passive constitutive law for the sheet cannot amplify the total
outgoing power. This includes simultaneous incidence from both sides.

```lean
theorem PhyslibElectromagnetism.Sheets.contraction {n : ℕ} (Y Z : Fin n → ℝ) (a b c d : Fin n → ℂ)
  (J M : (Fin n → ℂ) → (Fin n → ℂ) → Fin n → ℂ)
  (passive : ∀ (e h : Fin n → ℂ), 0 ≤ PhyslibElectromagnetism.Sheets.work e h (J e h) (M e h)) :
  have EL := fun j => a j + c j;
  have ER := fun j => d j + b j;
  have hL := fun j => ↑(Y j) * (a j - c j);
  have hR := fun j => ↑(Z j) * (d j - b j);
  have e := fun j => PhyslibElectromagnetism.Sheets.mean (EL j) (ER j);
  have h := fun j => PhyslibElectromagnetism.Sheets.mean (hL j) (hR j);
  hL - hR = J e h →
    EL - ER = M e h →
      PhyslibElectromagnetism.Sheets.flux Y c + PhyslibElectromagnetism.Sheets.flux Z d ≤
        PhyslibElectromagnetism.Sheets.flux Y a + PhyslibElectromagnetism.Sheets.flux Z b
```

Hypotheses:

- `passive : ∀ (e h : Fin n → ℂ), 0 ≤ PhyslibElectromagnetism.Sheets.work e h (J e h) (M e h)`

### `PhyslibElectromagnetism.Sheets.electric_limit`

With a single incident beam and identical media, any sheet with
continuous tangential E absorbs at most half the incident power. The
bound is attained at reflected field −a/2 and transmitted field a/2.

```lean
theorem PhyslibElectromagnetism.Sheets.electric_limit {n : ℕ} (Y : Fin n → ℝ) (hY : ∀ (j : Fin n), 0 ≤ Y j)
  (a c d : Fin n → ℂ) (continuity : d = a + c) :
  PhyslibElectromagnetism.Sheets.flux Y a ≤
    2 * (PhyslibElectromagnetism.Sheets.flux Y c + PhyslibElectromagnetism.Sheets.flux Y d)
```

Hypotheses:

- `hY : ∀ (j : Fin n), 0 ≤ Y j`
- `continuity : d = a + c`
