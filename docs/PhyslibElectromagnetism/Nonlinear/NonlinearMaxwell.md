# Instantaneous scalar Kerr and saturating dielectric response

Module `PhyslibElectromagnetism.Nonlinear.NonlinearMaxwell`, source [`PhyslibElectromagnetism/Nonlinear/NonlinearMaxwell.lean`](../../../PhyslibElectromagnetism/Nonlinear/NonlinearMaxwell.lean).

In a stationary, local dielectric let E be the real transverse electric
field in V/m and d = D/ε₀ the scaled electric displacement in V/m. The
linear relative permittivity is ε > 0. The scalar cubic coefficient χ
and saturation parameter β have units m²/V² and are nonnegative. β = 0
recovers the cubic law. No carrier averaging, dispersion or loss is used.

The energy density divided by ε₀ is E d minus the electric coenergy.
Its derivative supplies the power density E ∂ₜD after restoring ε₀.
All constitutive identities are pointwise, away from material interfaces.

### `PhyslibElectromagnetism.NonlinearMaxwell.displacement`

Electric displacement divided by the vacuum permittivity.

```lean
def PhyslibElectromagnetism.NonlinearMaxwell.displacement (ε χ β E : ℝ) : ℝ
```

Definition:

```lean
def displacement (ε χ β E : ℝ) : ℝ := ε*E + χ*E^3/(1 + β*E^2)
```

### `PhyslibElectromagnetism.NonlinearMaxwell.slope`

Incremental relative permittivity for small perturbations around E.

```lean
def PhyslibElectromagnetism.NonlinearMaxwell.slope (ε χ β E : ℝ) : ℝ
```

Definition:

```lean
def slope (ε χ β E : ℝ) : ℝ := ε + χ*E^2*(3 + β*E^2)/(1 + β*E^2)^2
```

### `PhyslibElectromagnetism.NonlinearMaxwell.displacement_deriv`

The scalar law has the stated differential response on the whole real
axis when the saturation parameter is nonnegative.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.displacement_deriv (ε χ β E : ℝ) (hβ : 0 ≤ β) :
  HasDerivAt (PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β)
    (PhyslibElectromagnetism.NonlinearMaxwell.slope ε χ β E) E
```

Hypotheses:

- `hβ : 0 ≤ β`

### `PhyslibElectromagnetism.NonlinearMaxwell.slope_lower`

Nonnegative cubic and saturation coefficients bound the differential
permittivity below by the linear relative permittivity.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.slope_lower (ε χ β E : ℝ) (hχ : 0 ≤ χ) (hβ : 0 ≤ β) :
  ε ≤ PhyslibElectromagnetism.NonlinearMaxwell.slope ε χ β E
```

Hypotheses:

- `hχ : 0 ≤ χ`
- `hβ : 0 ≤ β`

### `PhyslibElectromagnetism.NonlinearMaxwell.strict_increase`

For ε > 0, χ ≥ 0 and β ≥ 0 no two fields give the same displacement.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.strict_increase (ε χ β : ℝ) (hε : 0 < ε) (hχ : 0 ≤ χ)
  (hβ : 0 ≤ β) : StrictMono (PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β)
```

Hypotheses:

- `hε : 0 < ε`
- `hχ : 0 ≤ χ`
- `hβ : 0 ≤ β`

### `PhyslibElectromagnetism.NonlinearMaxwell.inverse_exists`

Every scaled displacement has one real field, bracketed by the
linear estimates ±|d|/ε. This includes zero displacement.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.inverse_exists (ε χ β d : ℝ) (hε : 0 < ε) (hχ : 0 ≤ χ)
  (hβ : 0 ≤ β) :
  ∃! E, |E| ≤ |d| / ε ∧ PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β E = d
```

Hypotheses:

- `hε : 0 < ε`
- `hχ : 0 ≤ χ`
- `hβ : 0 ≤ β`

### `PhyslibElectromagnetism.NonlinearMaxwell.coenergy`

Coenergy per ε₀, the primitive of d that vanishes at E = 0.

```lean
def PhyslibElectromagnetism.NonlinearMaxwell.coenergy (ε χ β E : ℝ) : ℝ
```

Definition:

```lean
def coenergy (ε χ β E : ℝ) : ℝ :=
  ε*E^2/2 + if β = 0 then χ*E^4/4
    else χ*(β*E^2 - Real.log (1 + β*E^2))/(2*β^2)
```

### `PhyslibElectromagnetism.NonlinearMaxwell.coenergy_deriv`

The logarithmic primitive and its cubic-law branch give the same
constitutive derivative as direct integration of d.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.coenergy_deriv (ε χ β E : ℝ) (hβ : 0 ≤ β) :
  HasDerivAt (PhyslibElectromagnetism.NonlinearMaxwell.coenergy ε χ β)
    (PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β E) E
```

Hypotheses:

- `hβ : 0 ≤ β`

### `PhyslibElectromagnetism.NonlinearMaxwell.storage`

Electric energy density per ε₀.

```lean
def PhyslibElectromagnetism.NonlinearMaxwell.storage (ε χ β E : ℝ) : ℝ
```

Definition:

```lean
def storage (ε χ β E : ℝ) := E * displacement ε χ β E - coenergy ε χ β E
```

### `PhyslibElectromagnetism.NonlinearMaxwell.storage_rate`

For a differentiable electric field at fixed position and constant
material parameters, stored power equals E times the displacement rate.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.storage_rate (ε χ β : ℝ) (hβ : 0 ≤ β) (E : ℝ → ℝ) (t v : ℝ)
  (he : HasDerivAt E v t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.NonlinearMaxwell.storage ε χ β (E s))
    (E t * (PhyslibElectromagnetism.NonlinearMaxwell.slope ε χ β (E t) * v)) t
```

Hypotheses:

- `hβ : 0 ≤ β`
- `he : HasDerivAt E v t`

### `PhyslibElectromagnetism.NonlinearMaxwell.kerr_storage`

For the pure Kerr law the quartic term in field energy has coefficient
3χ/4. The linear approximation E d / 2 would miss part of this term.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.kerr_storage (ε χ E : ℝ) :
  PhyslibElectromagnetism.NonlinearMaxwell.storage ε χ 0 E = ε * E ^ 2 / 2 + 3 * χ * E ^ 4 / 4
```

### `PhyslibElectromagnetism.NonlinearMaxwell.residual_bound`

The scaled displacement residual controls the field error in V/m.
For any trial field x and exact field y with d(y) = target, divide the
right-hand side by ε to bound |x − y|. All quantities are real.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.residual_bound (ε χ β x y target : ℝ) (hε : 0 < ε)
  (hχ : 0 ≤ χ) (hβ : 0 ≤ β)
  (hy : PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β y = target) :
  |x - y| ≤ |PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β x - target| / ε
```

Hypotheses:

- `hε : 0 < ε`
- `hχ : 0 ≤ χ`
- `hβ : 0 ≤ β`
- `hy : PhyslibElectromagnetism.NonlinearMaxwell.displacement ε χ β y = target`

### `PhyslibElectromagnetism.NonlinearMaxwell.poynting`

In a homogeneous region let Eₓ and Hᵧ be measured along a time
slice in seconds, with spatial derivatives Ez, Hz along +z at the same
event. For positive ε₀ and μ, the two curl equations with impressed
current density Jₓ in A/m² give the local energy balance in W/m³.
The electric energy uses E dD and the normal Poynting flux is Eₓ Hᵧ.

```lean
theorem PhyslibElectromagnetism.NonlinearMaxwell.poynting (ε₀ μ ε χ β Ez Hz J t v w : ℝ) (E H : ℝ → ℝ)
  (hβ : 0 ≤ β) (he : HasDerivAt E v t) (hh : HasDerivAt H w t)
  (ha : ε₀ * (PhyslibElectromagnetism.NonlinearMaxwell.slope ε χ β (E t) * v) = -Hz - J)
  (hf : μ * w = -Ez) :
  HasDerivAt
    (fun s => ε₀ * PhyslibElectromagnetism.NonlinearMaxwell.storage ε χ β (E s) + μ * H s ^ 2 / 2)
    (-(Ez * H t + E t * Hz) - E t * J) t
```

Hypotheses:

- `hβ : 0 ≤ β`
- `he : HasDerivAt E v t`
- `hh : HasDerivAt H w t`
- `ha : ε₀ * (PhyslibElectromagnetism.NonlinearMaxwell.slope ε χ β (E t) * v) = -Hz - J`
- `hf : μ * w = -Ez`
