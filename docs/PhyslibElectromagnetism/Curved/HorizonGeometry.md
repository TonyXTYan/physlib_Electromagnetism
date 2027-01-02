# Kerr–Newman horizon geometry and the first law

Module `PhyslibElectromagnetism.Curved.HorizonGeometry`, source [`PhyslibElectromagnetism/Curved/HorizonGeometry.lean`](../../../PhyslibElectromagnetism/Curved/HorizonGeometry.lean).

Use the advanced metric to compute the signed surface gravity and
the area of a section at fixed v. Integrate one azimuthal period,
omitting the polar axes of measure zero. The first law below concerns
differentiable paths within the Kerr–Newman family, including paths of
extremal solutions. It uses G = c = 1 and angular momentum J = Ma.

### `PhyslibElectromagnetism.Curved.Ingoing.roots`

The factorisation used by the SRKit and GRKit horizon checks,
written without division by the outer radius.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.roots {M a Q r : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
  PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0 ↔
    r = M + √(M ^ 2 - (a ^ 2 + Q ^ 2)) ∨ r = M - √(M ^ 2 - (a ^ 2 + Q ^ 2))
```

Hypotheses:

- `h : a ^ 2 + Q ^ 2 ≤ M ^ 2`

### `PhyslibElectromagnetism.Curved.Ingoing.surface_gravity`

Non-affinity ∇χχ = κχ for χ = ∂ᵥ + Ω ∂ψ with Ω held fixed.
This computes the signed surface gravity (r−M)/(r²+a²), including
zero on an extremal horizon. The partial derivatives of these constant
components vanish.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.surface_gravity {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0)
  (k : PhyslibElectromagnetism.Curved.Idx) :
  have χ :=
    PhyslibElectromagnetism.Curved.Ingoing.generator
      (PhyslibElectromagnetism.Curved.Ingoing.omega a (x.val 3 (Sum.inr 0)));
  ∑ i, ∑ j, (PhyslibElectromagnetism.Curved.Ingoing.chart M a Q).christoffel x k i j * χ i * χ j =
    (x.val 3 (Sum.inr 0) - M) / (x.val 3 (Sum.inr 0) ^ 2 + a ^ 2) * χ k
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Ingoing.regular a x`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q (x.val 3 (Sum.inr 0)) = 0`

### `PhyslibElectromagnetism.Curved.Ingoing.areaDensity`

Area density of the induced metric on a section at fixed v and r.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.areaDensity (M a Q r u : ℝ) : ℝ
```

Definition:

```lean
def areaDensity (M a Q r u : ℝ) :=
  let z : SpaceTime 3 := ⟨fun i => if i = R₁ then r else if i = U₂ then u else 0⟩
  let g := metric M a Q z
  Real.sqrt (g U₂ U₂ * g P₃ P₃ - g U₂ P₃ * g P₃ U₂)
```

### `PhyslibElectromagnetism.Curved.Ingoing.area`

Area of a section with a 2π-periodic azimuth.

```lean
def PhyslibElectromagnetism.Curved.Ingoing.area (M a Q r : ℝ) : ℝ
```

Definition:

```lean
def area (M a Q r : ℝ) :=
  2 * Real.pi * ∫ u in Set.Ioo (-1 : ℝ) 1, areaDensity M a Q r u
```

### `PhyslibElectromagnetism.Curved.Ingoing.area_density`

The area density is constant in u on any nonzero horizon.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.area_density {M a Q r u : ℝ} (hr : r ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0) (hu : u ∈ Set.Ioo (-1) 1) :
  PhyslibElectromagnetism.Curved.Ingoing.areaDensity M a Q r u = r ^ 2 + a ^ 2
```

Hypotheses:

- `hr : r ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0`
- `hu : u ∈ Set.Ioo (-1) 1`

### `PhyslibElectromagnetism.Curved.Ingoing.area_eq`

The metric integral gives 4π(r²+a²) on both nonzero roots.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.area_eq {M a Q r : ℝ} (hr : r ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0) :
  PhyslibElectromagnetism.Curved.Ingoing.area M a Q r = 4 * Real.pi * (r ^ 2 + a ^ 2)
```

Hypotheses:

- `hr : r ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0`

### `PhyslibElectromagnetism.Curved.Ingoing.smarr`

Smarr relation with the signed non-affinity, angular velocity
and electric potential of the advanced generator.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.smarr {M a Q r : ℝ} (hr : r ≠ 0)
  (hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0) :
  M =
    (r - M) / (r ^ 2 + a ^ 2) * PhyslibElectromagnetism.Curved.Ingoing.area M a Q r /
          (4 * Real.pi) +
        2 * PhyslibElectromagnetism.Curved.Ingoing.omega a r * (M * a) +
      Q * r / (r ^ 2 + a ^ 2) * Q
```

Hypotheses:

- `hr : r ≠ 0`
- `hd : PhyslibElectromagnetism.Curved.Rotating.delta M a Q r = 0`

### `PhyslibElectromagnetism.Curved.Ingoing.first_law`

First law along any differentiable family of nonzero horizon
radii. Both the area derivative and angular momentum derivative here
are derivatives of the actual functions of the varying parameters.

```lean
theorem PhyslibElectromagnetism.Curved.Ingoing.first_law {m b q r : ℝ → ℝ} {t dm db dq dr : ℝ}
  (hm : HasDerivAt m dm t) (hb : HasDerivAt b db t) (hq : HasDerivAt q dq t)
  (hr : HasDerivAt r dr t) (hn : r t ≠ 0)
  (hd :
    ∀ᶠ (s : ℝ) in nhds t,
      PhyslibElectromagnetism.Curved.Rotating.delta (m s) (b s) (q s) (r s) = 0) :
  dm =
    (r t - m t) / (r t ^ 2 + b t ^ 2) / (8 * Real.pi) *
          deriv (fun s => PhyslibElectromagnetism.Curved.Ingoing.area (m s) (b s) (q s) (r s)) t +
        PhyslibElectromagnetism.Curved.Ingoing.omega (b t) (r t) * deriv (fun s => m s * b s) t +
      q t * r t / (r t ^ 2 + b t ^ 2) * dq
```

Hypotheses:

- `hm : HasDerivAt m dm t`
- `hb : HasDerivAt b db t`
- `hq : HasDerivAt q dq t`
- `hr : HasDerivAt r dr t`
- `hn : r t ≠ 0`
- `hd : ∀ᶠ (s : ℝ) in nhds t, PhyslibElectromagnetism.Curved.Rotating.delta (m s) (b s) (q s) (r s) = 0`
