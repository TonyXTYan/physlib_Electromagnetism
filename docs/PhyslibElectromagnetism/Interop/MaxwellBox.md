# Charge balance for the corrected Maxwell equations

Module `PhyslibElectromagnetism.Interop.MaxwellBox`, source [`PhyslibElectromagnetism/Interop/MaxwellBox.lean`](../../../PhyslibElectromagnetism/Interop/MaxwellBox.lean).

At rest, MaxwellLean converts Maxwell's corrected system to Physlib's SI
conventions with μ₀ = 4πμ and ε₀ = 1/k. PhyslibAlpha then gives the flux of
conduction current across the outward-oriented faces of a coordinate box.
No exchange of a derivative and an integral is needed.

### `PhyslibElectromagnetism.Interop.maxwell1873_box_current`

The corrected rest-frame equations imply a balance of conduction current on
a coordinate box. The charge derivative is taken inside the integral.

```lean
theorem PhyslibElectromagnetism.Interop.maxwell1873_box_current (M : Maxwell.Maxwell1873) (hrest : M.v = 0)
  (hμ : 0 < M.μ) (hk : 0 < M.k) (hA : Maxwell.VectorField.ContDiff (↑⊤) M.A)
  (hΨ : ContDiff ℝ (↑⊤) M.Ψ) (he : ContDiff ℝ (↑⊤) M.e) (hJ : Maxwell.VectorField.ContDiff (↑⊤) M.J)
  (t : Time) (a b : Fin 3 → ℝ) (hle : a ≤ b) :
  have c := (Maxwell.PhyslibBridge.freeSpace M.μ M.k hμ hk).c;
  Electromagnetism.LorentzCurrentDensity.boxOutwardCurrent c
      (Maxwell.PhyslibBridge.toLorentzCurrent c M.e M.J) t a b =
    -∫ (x : Fin 3 → ℝ) in Set.Icc a b,
        Time.deriv (fun s => Maxwell.PhyslibBridge.toP M.e s { val := x }) t
```

Hypotheses:

- `hrest : M.v = 0`
- `hμ : 0 < M.μ`
- `hk : 0 < M.k`
- `hA : Maxwell.VectorField.ContDiff (↑⊤) M.A`
- `hΨ : ContDiff ℝ (↑⊤) M.Ψ`
- `he : ContDiff ℝ (↑⊤) M.e`
- `hJ : Maxwell.VectorField.ContDiff (↑⊤) M.J`
- `hle : a ≤ b`

### `PhyslibElectromagnetism.Interop.ChargedBox.charge`

Spatially uniform charge density in the example.

```lean
def PhyslibElectromagnetism.Interop.ChargedBox.charge (X : Maxwell.Spacetime) : ℝ
```

Definition:

```lean
def charge (X : Maxwell.Spacetime) : ℝ := Real.exp X.1
```

### `PhyslibElectromagnetism.Interop.ChargedBox.ux`

The x component of the electric field for the example.

```lean
def PhyslibElectromagnetism.Interop.ChargedBox.ux (X : Maxwell.Spacetime) : ℝ
```

Definition:

```lean
def ux (X : Maxwell.Spacetime) : ℝ := charge X * X.2.1
```

### `PhyslibElectromagnetism.Interop.ChargedBox.model`

A smooth solution at rest with μ = k = ρ = 1, charge density exp(t) and
current (−x exp(t), 0, 0). The sign follows the printed resistance equation
E = −ρ J. This example tests charge balance, without a passivity assumption.

```lean
def PhyslibElectromagnetism.Interop.ChargedBox.model : Maxwell.Maxwell1873
```

Definition:

```lean
def model : Maxwell1873 := { Maxwell1873.vacuum with
  F := -ux
  F_smooth := smooth_ux.neg.of_le (by simp)
  P := ux
  ρ := 1
  p := -ux
  f := ux
  e := charge
  eqB_β := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dz, pd_neg, pd_ux, eZ]
  eqB_γ := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dy, pd_neg, pd_ux, eY]
  eqD_P := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dt, pd_neg, pd_ux, eT, ux, mul_comm]
  eqA_p := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dt, pd_ux, eT, ux, mul_comm]
  eqE_P := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqF_P := fun X => by simp
  eqF_Q := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqF_R := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum]
  eqG' := fun X => by simp [Maxwell1873.vacuum, MaxwellAF.vacuum, dx, pd_ux, eX] }
```

### `PhyslibElectromagnetism.Interop.ChargedBox.cube`

The growing charge in the unit cube corresponds to a negative outward current.

```lean
theorem PhyslibElectromagnetism.Interop.ChargedBox.cube (t : Time) :
  have c :=
    (Maxwell.PhyslibBridge.freeSpace PhyslibElectromagnetism.Interop.ChargedBox.model.μ
        PhyslibElectromagnetism.Interop.ChargedBox.model.k ⋯ ⋯).c;
  Electromagnetism.LorentzCurrentDensity.boxOutwardCurrent c
      (Maxwell.PhyslibBridge.toLorentzCurrent c PhyslibElectromagnetism.Interop.ChargedBox.model.e
        PhyslibElectromagnetism.Interop.ChargedBox.model.J)
      t 0 1 =
    -Real.exp t.val
```
