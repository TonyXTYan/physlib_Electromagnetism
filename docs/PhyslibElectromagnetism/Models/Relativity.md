# Electromagnetic invariants under an arbitrary inertial boost

Module `PhyslibElectromagnetism.Models.Relativity`, source [`PhyslibElectromagnetism/Models/Relativity.lean`](../../../PhyslibElectromagnetism/Models/Relativity.lean).

Use right-handed Cartesian components in coincident inertial axes at one
event. Write E for electric field and F for cB, both in V/m. The primed
observer moves at +cβ in the unprimed frame. The passive transformation of
the electric field is the input law. By duality the same expression with
(F, −E) gives F′. The algebraic invariants hold for every subluminal β,
including zero. They make no assumptions on field derivatives or sources.

### `PhyslibElectromagnetism.Relativity.gamma`

Lorentz factor for |β| < 1.

```lean
def PhyslibElectromagnetism.Relativity.gamma (β : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
def gamma (β : Vec) : ℝ := 1 / Real.sqrt (1 - β ⬝ᵥ β)
```

### `PhyslibElectromagnetism.Relativity.boost`

Electric field in the moving frame, with F = cB and |β| < 1.

```lean
def PhyslibElectromagnetism.Relativity.boost (β E F : Fin 3 → ℝ) : Fin 3 → ℝ
```

Definition:

```lean
def boost (β E F : Vec) : Vec :=
  gamma β • (E + β ⨯₃ F) - (gamma β ^ 2 / (gamma β + 1) * (β ⬝ᵥ E)) • β
```

### `PhyslibElectromagnetism.Relativity.mixed_invariant`

The mixed invariant E·F is unchanged. Dividing by c gives E·B.

```lean
theorem PhyslibElectromagnetism.Relativity.mixed_invariant {β : Fin 3 → ℝ} (h : β ⬝ᵥ β < 1)
  (E F : Fin 3 → ℝ) :
  PhyslibElectromagnetism.Relativity.boost β E F ⬝ᵥ
      PhyslibElectromagnetism.Relativity.boost β F (-E) =
    E ⬝ᵥ F
```

Hypotheses:

- `h : β ⬝ᵥ β < 1`

### `PhyslibElectromagnetism.Relativity.square_invariant`

The signed difference of squared magnitudes E² − c²B² is unchanged.

```lean
theorem PhyslibElectromagnetism.Relativity.square_invariant {β : Fin 3 → ℝ} (h : β ⬝ᵥ β < 1)
  (E F : Fin 3 → ℝ) :
  PhyslibElectromagnetism.Relativity.boost β E F ⬝ᵥ PhyslibElectromagnetism.Relativity.boost β E F -
      PhyslibElectromagnetism.Relativity.boost β F (-E) ⬝ᵥ
        PhyslibElectromagnetism.Relativity.boost β F (-E) =
    E ⬝ᵥ E - F ⬝ᵥ F
```

Hypotheses:

- `h : β ⬝ᵥ β < 1`

### `PhyslibElectromagnetism.Relativity.retarded_length`

For a uniformly moving point charge let r > 0 be the simultaneous
separation in metres, m the velocity β projected on the separation direction,
and q = 1−|β|² > 0. The past-light-cone equation has exactly one positive
light-travel length L = c(t−tᵣ). Its value is given here in metres.

```lean
theorem PhyslibElectromagnetism.Relativity.retarded_length (r m q : ℝ) (hr : 0 < r) (hq : 0 < q) :
  have L := r * (√(m ^ 2 + q) + m) / q;
  0 < L ∧ ∀ (s : ℝ), 0 < s → (q * s ^ 2 - 2 * r * m * s - r ^ 2 = 0 ↔ s = L)
```

Hypotheses:

- `hr : 0 < r`
- `hq : 0 < q`
