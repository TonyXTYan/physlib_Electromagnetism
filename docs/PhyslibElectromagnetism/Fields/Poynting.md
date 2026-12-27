# Local energy balance in a linear medium

Module `PhyslibElectromagnetism.Fields.Poynting`, source [`PhyslibElectromagnetism/Fields/Poynting.lean`](../../../PhyslibElectromagnetism/Fields/Poynting.lean).

In a fixed right-handed Cartesian frame use real instantaneous fields E (V/m)
and H (A/m), time in seconds and position in metres. At the observation point
take scalar, time-independent permittivity ε (F/m) and permeability μ (H/m).
The current density J (A/m²) excludes displacement current. Positive E · J
means work done by the field on matter. No assumption of a potential is needed.

The curl equations hold at a single event. For example, spatially uniform
E(t) = E₀ + t v, constant H and J = −ε v satisfy both, even for nonzero v.
The spatial fields at the observation time must be differentiable everywhere
as required by `Space.div_cross`. This excludes singular sources and jumps.
No integration over a boundary or time averaging is performed.

### `PhyslibElectromagnetism.Poynting.density`

Energy per volume (J/m³) for real fields in a linear isotropic medium.

```lean
def PhyslibElectromagnetism.Poynting.density (ε μ : ℝ) (E H : EuclideanSpace ℝ (Fin 3)) : ℝ
```

Definition:

```lean
noncomputable def density (ε μ : ℝ) (E H : Vec) : ℝ :=
  ε / 2 * ‖E‖ ^ 2 + μ / 2 * ‖H‖ ^ 2
```

### `PhyslibElectromagnetism.Poynting.density_nonneg`

Nonnegative permittivity and permeability imply nonnegative field energy.

```lean
theorem PhyslibElectromagnetism.Poynting.density_nonneg {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
  (E H : EuclideanSpace ℝ (Fin 3)) : 0 ≤ PhyslibElectromagnetism.Poynting.density ε μ E H
```

Hypotheses:

- `hε : 0 ≤ ε`
- `hμ : 0 ≤ μ`

### `PhyslibElectromagnetism.Poynting.local_balance`

Poynting's theorem (W/m³). Assume differentiable spatial slices and time
derivatives at the event, Faraday's law and Ampère's law with displacement
current. The time derivative of stored energy equals minus the divergence of
E × H minus work on matter. The identity needs no sign condition on ε or μ.

```lean
theorem PhyslibElectromagnetism.Poynting.local_balance {E H : ℝ → Space → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
  {x : Space} {ε μ : ℝ} {Et Ht J : EuclideanSpace ℝ (Fin 3)} (hE : Differentiable ℝ (E t))
  (hH : Differentiable ℝ (H t)) (dE : HasDerivAt (fun s => E s x) Et t)
  (dH : HasDerivAt (fun s => H s x) Ht t) (faraday : Space.curl (E t) x = -μ • Ht)
  (ampere : Space.curl (H t) x = J + ε • Et) :
  HasDerivAt (fun s => PhyslibElectromagnetism.Poynting.density ε μ (E s x) (H s x))
    (-Space.div
          (fun y =>
            (fun a b =>
                (WithLp.equiv 2 (Fin 3 → ℝ)).symm
                  ((crossProduct ((WithLp.equiv 2 (Fin 3 → ℝ)) a))
                    ((WithLp.equiv 2 (Fin 3 → ℝ)) b)))
              (E t y) (H t y))
          x -
      inner ℝ (E t x) J)
    t
```

Hypotheses:

- `hE : Differentiable ℝ (E t)`
- `hH : Differentiable ℝ (H t)`
- `dE : HasDerivAt (fun s => E s x) Et t`
- `dH : HasDerivAt (fun s => H s x) Ht t`
- `faraday : Space.curl (E t) x = -μ • Ht`
- `ampere : Space.curl (H t) x = J + ε • Et`

### `PhyslibElectromagnetism.Poynting.ohmic_dissipation`

In a conductor with only Ohmic current σ E and σ ≥ 0 (S/m), the time
derivative plus outward flux divergence is nonpositive. Inward flux can
still raise the local stored energy. Regularity and Faraday are as above.

```lean
theorem PhyslibElectromagnetism.Poynting.ohmic_dissipation {E H : ℝ → Space → EuclideanSpace ℝ (Fin 3)}
  {t : ℝ} {x : Space} {ε μ : ℝ} {Et Ht : EuclideanSpace ℝ (Fin 3)} {σ : ℝ} (hσ : 0 ≤ σ)
  (hE : Differentiable ℝ (E t)) (hH : Differentiable ℝ (H t))
  (dE : HasDerivAt (fun s => E s x) Et t) (dH : HasDerivAt (fun s => H s x) Ht t)
  (faraday : Space.curl (E t) x = -μ • Ht) (ampere : Space.curl (H t) x = σ • E t x + ε • Et) :
  deriv (fun s => PhyslibElectromagnetism.Poynting.density ε μ (E s x) (H s x)) t +
      Space.div
        (fun y =>
          (fun a b =>
              (WithLp.equiv 2 (Fin 3 → ℝ)).symm
                ((crossProduct ((WithLp.equiv 2 (Fin 3 → ℝ)) a)) ((WithLp.equiv 2 (Fin 3 → ℝ)) b)))
            (E t y) (H t y))
        x ≤
    0
```

Hypotheses:

- `hσ : 0 ≤ σ`
- `hE : Differentiable ℝ (E t)`
- `hH : Differentiable ℝ (H t)`
- `dE : HasDerivAt (fun s => E s x) Et t`
- `dH : HasDerivAt (fun s => H s x) Ht t`
- `faraday : Space.curl (E t) x = -μ • Ht`
- `ampere : Space.curl (H t) x = σ • E t x + ε • Et`
