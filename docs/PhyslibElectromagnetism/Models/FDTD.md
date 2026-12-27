# Continuum balances for one-dimensional dispersive propagation

Module `PhyslibElectromagnetism.Models.FDTD`, source [`PhyslibElectromagnetism/Models/FDTD.lean`](../../../PhyslibElectromagnetism/Models/FDTD.lean).

In a right-handed frame let z be position in metres, t time in seconds.
The only field components are Eₓ in V/m, Hᵧ in A/m and Pₓ in C/m².
The signed Poynting flux along +z is Eₓ Hᵧ in W/m². Use absolute,
time-independent background permittivity ε and permeability μ. The
polarisation current is J = ∂ₜP in A/m² and I is an impressed current
density along x in A/m². The oscillator coupling κ is ε₀ times its strength.

These are local differential identities in a smooth region. They do not
assume global smoothness at an interface or address a discrete time step.

### `PhyslibElectromagnetism.FDTD.density`

Instantaneous energy density in J/m³, with electric and magnetic
field terms and one Lorentz or Drude storage term.

```lean
def PhyslibElectromagnetism.FDTD.density (ε μ ω₀ κ E H P J : ℝ) : ℝ
```

Definition:

```lean
def density (ε μ ω₀ κ E H P J : ℝ) :=
  (ε*E^2 + μ*H^2 + (J^2 + ω₀^2*P^2)/κ) / 2
```

### `PhyslibElectromagnetism.FDTD.flux_derivative`

The spatial flux derivative follows from the two spatial slices at
the observation time.

```lean
theorem PhyslibElectromagnetism.FDTD.flux_derivative (E H : ℝ → ℝ) (z Ez Hz : ℝ) (he : HasDerivAt E Ez z)
  (hh : HasDerivAt H Hz z) : HasDerivAt (fun x => E x * H x) (Ez * H z + E z * Hz) z
```

Hypotheses:

- `he : HasDerivAt E Ez z`
- `hh : HasDerivAt H Hz z`

### `PhyslibElectromagnetism.FDTD.energy_rate`

Maxwell and a polarisation oscillator with positive ε, μ and κ give
the negative flux divergence, source work and damping terms in the
energy derivative. Ez and Hz are the spatial derivatives at this event.
For passive damping choose γ ≥ 0.

```lean
theorem PhyslibElectromagnetism.FDTD.energy_rate (E H P J : ℝ → ℝ) (ε μ ω₀ γ κ t Ez Hz I : ℝ) (hε : 0 < ε)
  (hμ : 0 < μ) (hκ : 0 < κ) (he : HasDerivAt E ((-Hz - J t - I) / ε) t)
  (hh : HasDerivAt H (-Ez / μ) t) (hp : HasDerivAt P (J t) t)
  (hj : HasDerivAt J (κ * E t - γ * J t - ω₀ ^ 2 * P t) t) :
  HasDerivAt (fun s => PhyslibElectromagnetism.FDTD.density ε μ ω₀ κ (E s) (H s) (P s) (J s))
    (-(Ez * H t + E t * Hz) - E t * I - γ * J t ^ 2 / κ) t
```

Hypotheses:

- `hε : 0 < ε`
- `hμ : 0 < μ`
- `hκ : 0 < κ`
- `he : HasDerivAt E ((-Hz - J t - I) / ε) t`
- `hh : HasDerivAt H (-Ez / μ) t`
- `hp : HasDerivAt P (J t) t`
- `hj : HasDerivAt J (κ * E t - γ * J t - ω₀ ^ 2 * P t) t`

### `PhyslibElectromagnetism.FDTD.travelling`

In a nondispersive source-free medium a unit-direction travelling
profile F(t − z/v) with v > 0 and Z = μv solves both curl equations when
ε μ v² = 1. The given derivative is at the retarded time.

```lean
theorem PhyslibElectromagnetism.FDTD.travelling (F : ℝ → ℝ) (ε μ v t z slope : ℝ) (hμ : 0 < μ) (hv : 0 < v)
  (speed : ε * μ * v ^ 2 = 1) (profile : HasDerivAt F slope (t - z / v)) :
  HasDerivAt (fun x => F (t - x / v) / (μ * v)) (-ε * slope) z ∧
    HasDerivAt (fun x => F (t - x / v)) (-μ * (slope / (μ * v))) z ∧
      HasDerivAt (fun s => F (s - z / v)) slope t ∧
        HasDerivAt (fun s => F (s - z / v) / (μ * v)) (slope / (μ * v)) t
```

Hypotheses:

- `hμ : 0 < μ`
- `hv : 0 < v`
- `speed : ε * μ * v ^ 2 = 1`
- `profile : HasDerivAt F slope (t - z / v)`
