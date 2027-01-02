# Flux conservation from the rotating horizon to exterior spheres

Module `PhyslibElectromagnetism.Curved.ShellTransport`, source [`PhyslibElectromagnetism/Curved/ShellTransport.lean`](../../../PhyslibElectromagnetism/Curved/ShellTransport.lean).

Work on each finite radial shell. The two-variable integrability
condition below is imposed only on the radial derivative of the
energy current. Polar sections may be singular at the endpoints
provided their boundary flux cancels. Fubini and the fundamental
theorem of calculus then propagate the net power to every sphere.

### `PhyslibElectromagnetism.Curved.Superradiance.transportDensity`

Radial derivative of the stationary energy current.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.transportDensity (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (t ψ r u : ℝ) : ℝ
```

Definition:

```lean
def transportDensity (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (t ψ r u : ℝ) : ℝ :=
  ∂_ R₁ (fun y => current M a Q F G y R₁ V₀) (sectionLine t r ψ u)
```

### `PhyslibElectromagnetism.Curved.Superradiance.Shell`

Regularity and physical boundary conditions for an exterior shell.
The inner endpoint may be the future horizon.

```lean
structure PhyslibElectromagnetism.Curved.Superradiance.Shell (M a Q ω : ℝ) (m : ℤ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (t ψ h R : ℝ) : Prop
```

Definition:

```lean
structure Shell (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor)
    (t ψ h R : ℝ) : Prop where
  positive : 0 < h
  order : h ≤ R
  mode : ∀ r ∈ Ioo h R, ∀ u ∈ Ioo (-1 : ℝ) 1, Helical M a Q ω m F G (sectionLine t r ψ u)
  faces : ∀ u ∈ Ioo (-1 : ℝ) 1, ContinuousOn
    (fun r => average M a Q F G V₀ (sectionLine t r ψ u)) (Icc h R)
  outer : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t R ψ u)) volume (-1) 1
  inner : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t h ψ u)) volume (-1) 1
  poles : ∀ r ∈ Ioo h R, ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧ b 1 = b (-1) ∧
    ∀ u ∈ Ioo (-1 : ℝ) 1, b u = -current M a Q F G (sectionLine t r ψ u) U₂ V₀
  integrable : Integrable (Function.uncurry (transportDensity M a Q F G t ψ))
    ((volume.restrict (Ioo h R)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
```

### `PhyslibElectromagnetism.Curved.Superradiance.Shell.polar`

Derivative along a polar line agrees with that along a radial line
after changing from the radial to the negative polar current.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Shell.polar {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ R u r : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R)
  (hr : r ∈ Set.Ioo h R) (hu : u ∈ Set.Ioo (-1) 1) :
  HasDerivAt
    (fun y =>
      -PhyslibElectromagnetism.Curved.Superradiance.current M a Q F G
          (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t r ψ y) (Sum.inr 1)
          (Sum.inl 0))
    (PhyslibElectromagnetism.Curved.Superradiance.transportDensity M a Q F G t ψ r u) u
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R`
- `hr : r ∈ Set.Ioo h R`
- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Superradiance.Shell.conservation`

The radial flux has constant latitude integral. This is the
conservation step from the field equations to the two ends.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Shell.conservation {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ R : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R) :
  PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t R ψ F G (Sum.inl 0) =
    PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0)
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R`

### `PhyslibElectromagnetism.Curved.Superradiance.Shell.extraction_iff`

The sign of the net energy flux on any exterior sphere is
therefore fixed by the horizon detuning.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.Shell.extraction_iff {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ R u : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R)
  (q : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) (hw : 0 < ω)
  (hu : u ∈ Set.Ioo (-1) 1)
  (hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0) :
  PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t R ψ F G (Sum.inl 0) < 0 ↔
    ω < ↑m * PhyslibElectromagnetism.Curved.Superradiance.spin a h
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.Shell M a Q ω m F G t ψ h R`
- `q : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
- `hw : 0 < ω`
- `hu : u ∈ Set.Ioo (-1) 1`
- `hf : PhyslibElectromagnetism.Curved.Superradiance.transverse M a Q t h ψ F G u ≠ 0`
