# Integrated angular momentum and Killing-energy flux

Module `PhyslibElectromagnetism.Curved.HelicalBalance`, source [`PhyslibElectromagnetism/Curved/HelicalBalance.lean`](../../../PhyslibElectromagnetism/Curved/HelicalBalance.lean).

At each latitude the mismatch in the flux ratio is an exact
derivative. The correction is the alternating product of the two
quadratures of the vψ field and the ur density. At the poles a
regular mode has no boundary contribution. We make this endpoint
condition explicit and allow the angular chart itself to be singular.

### `PhyslibElectromagnetism.Curved.Superradiance.sectionLine`

A polar coordinate line of a horizon cross-section at fixed
advanced time t and azimuth ψ.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.sectionLine (t h ψ u : ℝ) : SpaceTime
```

Definition:

```lean
def sectionLine (t h ψ u : ℝ) : SpaceTime 3 :=
  (⟨Sum.elim (fun _ => t) ![h,0,ψ]⟩ : SpaceTime 3) + u • Lorentz.Vector.basis U₂
```

### `PhyslibElectromagnetism.Curved.Superradiance.section_radius`

Radius is constant on the line.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.section_radius (t h ψ u : ℝ) :
  (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u).val 3 (Sum.inr 0) = h
```

### `PhyslibElectromagnetism.Curved.Superradiance.section_latitude`

The polar coordinate on the line is precisely u.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.section_latitude (t h ψ u : ℝ) :
  (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u).val 3 (Sum.inr 1) = u
```

### `PhyslibElectromagnetism.Curved.Superradiance.correction`

The polar boundary correction in the two-quadrature identity.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.correction (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime) : ℝ
```

Definition:

```lean
def correction (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (x : SpaceTime 3) :=
  density M a Q F x U₂ R₁ * G x V₀ P₃ - density M a Q G x U₂ R₁ * F x V₀ P₃
```

### `PhyslibElectromagnetism.Curved.Superradiance.average`

The sum of the two real quadrature currents. This is twice
the phase-averaged stress current in the chosen normalisation.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.average (M a Q : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (j : PhyslibElectromagnetism.Curved.Idx)
  (x : SpaceTime) : ℝ
```

Definition:

```lean
def average (M a Q : ℝ) (F G : SpaceTime 3 → Tensor) (j : Idx) (x : SpaceTime 3) :=
  radial M a Q F x j + radial M a Q G x j
```

### `PhyslibElectromagnetism.Curved.Superradiance.correction_derivative`

Both Maxwell equations together force an exact polar derivative.
This is the local origin of the integrated flux ratio m/ω.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.correction_derivative {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ u : ℝ}
  (hx :
    PhyslibElectromagnetism.Curved.Ingoing.regular a
      (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u))
  (p :
    PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G
      (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u)) :
  HasDerivAt
    (fun y =>
      PhyslibElectromagnetism.Curved.Superradiance.correction M a Q F G
        (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ y))
    (↑m *
        PhyslibElectromagnetism.Curved.Superradiance.average M a Q F G (Sum.inl 0)
          (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u) +
      ω *
        PhyslibElectromagnetism.Curved.Superradiance.average M a Q F G (Sum.inr 2)
          (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u))
    u
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u)`
- `p : PhyslibElectromagnetism.Curved.Superradiance.Helical M a Q ω m F G (PhyslibElectromagnetism.Curved.Superradiance.sectionLine t h ψ u)`

### `PhyslibElectromagnetism.Curved.Superradiance.integrated`

Latitude-integrated stress in a Killing direction for both
quadratures. Inward energy corresponds to j = v.

```lean
def PhyslibElectromagnetism.Curved.Superradiance.integrated (M a Q t h ψ : ℝ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def integrated (M a Q t h ψ : ℝ) (F G : SpaceTime 3 → Tensor) (j : Idx) :=
  ∫ u in (-1 : ℝ)..1, average M a Q F G j (sectionLine t h ψ u)
```

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode`

Hypotheses on the physical strip. Only the integrated flux
components need to be integrable. For the angular boundary term
we ask for a continuous extension with equal values at the poles.

```lean
structure PhyslibElectromagnetism.Curved.Superradiance.RegularMode (M a Q ω : ℝ) (m : ℤ)
  (F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (t h ψ : ℝ) : Prop
```

Definition:

```lean
structure RegularMode (M a Q ω : ℝ) (m : ℤ) (F G : SpaceTime 3 → Tensor)
    (t h ψ : ℝ) : Prop where
  mode : ∀ u ∈ Ioo (-1 : ℝ) 1, Helical M a Q ω m F G (sectionLine t h ψ u)
  energy : IntervalIntegrable
    (fun u => average M a Q F G V₀ (sectionLine t h ψ u)) volume (-1) 1
  angular : IntervalIntegrable
    (fun u => average M a Q F G P₃ (sectionLine t h ψ u)) volume (-1) 1
  poles : ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧ b 1 = b (-1) ∧
    ∀ u ∈ Ioo (-1 : ℝ) 1, b u = correction M a Q F G (sectionLine t h ψ u)
```

### `PhyslibElectromagnetism.Curved.Superradiance.RegularMode.ratio`

The integrated energy and angular momentum currents are in the
ratio enforced by the helical frequency law.

```lean
theorem PhyslibElectromagnetism.Curved.Superradiance.RegularMode.ratio {M a Q h ω : ℝ} {m : ℤ}
  {F G : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {t ψ : ℝ}
  (p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ)
  (H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h) :
  ↑m * PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inl 0) +
      ω * PhyslibElectromagnetism.Curved.Superradiance.integrated M a Q t h ψ F G (Sum.inr 2) =
    0
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Superradiance.RegularMode M a Q ω m F G t h ψ`
- `H : PhyslibElectromagnetism.Curved.Superradiance.Horizon M a Q h`
