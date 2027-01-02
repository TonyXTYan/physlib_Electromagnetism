# Cancellation in the signed exponential coordinates

Module `PhyslibElectromagnetism.Curved.RateSplit`, source [`PhyslibElectromagnetism/Curved/RateSplit.lean`](../../../PhyslibElectromagnetism/Curved/RateSplit.lean).

The advanced time equation has a pole at Δ = 0. Its residue in the
logarithmic V derivative is (w+P)/2. The U derivative has residue
(w−P)/2. On the mass shell the product of these numerators has a
factor Δ, so the appropriate quotient extends at a transverse
crossing. At a critical turn we instead cancel in their difference.

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.κ`

Surface gravity of a simple horizon.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.κ (M a h : ℝ) : ℝ
```

Definition:

```lean
def κ (M a h : ℝ) := (h-M)/(h^2+a^2)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.speed`

Affine logarithmic V velocity from the advanced time equation,
with j = 1/Σ, w = Σ dr/dτ. Used off both horizons.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.speed
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q h r j w : ℝ) : ℝ
```

Definition:

```lean
def speed (M a Q h r j w : ℝ) :=
  κ M a h * j * ((r^2+a^2)*(w+g.P a Q r)/delta M a Q r +
    (a*g.L - g.E*(r^2+a^2-j⁻¹)))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.rest`

Part of the logarithmic derivative regular at the chosen root.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Integrals.rest
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q h r j w : ℝ) : ℝ
```

Definition:

```lean
def rest (M a Q h r j w : ℝ) :=
  (κ M a h*(r+h)-1/2)/(r+h-2*M) * (w+g.P a Q r) +
    κ M a h * (a*g.L - g.E*(r^2+a^2-j⁻¹))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.factor_root`

Δ in terms of the chosen root and the other root 2M−h.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.factor_root {M a Q h : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (s : ℝ) :
  PhyslibElectromagnetism.Curved.Rotating.delta M a Q s = (s - h) * (s + h - 2 * M)
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.split_rate`

Split the advanced rate into its residue and its regular part.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.split_rate {M a Q h : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals)
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) {s : ℝ} (hs : s ≠ h)
  (ho : s + h - 2 * M ≠ 0) (i v : ℝ) :
  g.speed M a Q h s i v = i * ((v + g.P a Q s) / (2 * (s - h)) + g.rest M a Q h s i v)
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hs : s ≠ h`
- `ho : s + h - 2 * M ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.critical_shift`

The pole in the difference of the rates cancels when P(h) = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.critical_shift {a Q h : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (hh : g.P a Q h = 0) {s : ℝ} (hs : s ≠ h) :
  g.P a Q s / (s - h) = g.E * (s + h) - g.q * Q
```

Hypotheses:

- `hh : g.P a Q h = 0`
- `hs : s ≠ h`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.products`

On the shell, rationalise either singular branch by the other.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.products {M a Q h : ℝ}
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals)
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) {s v : ℝ} (hv : v ^ 2 = g.R M a Q s) :
  (v - g.P a Q s) * (v + g.P a Q s) = -((s - h) * (s + h - 2 * M)) * (g.μ * s ^ 2 + g.K)
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hv : v ^ 2 = g.R M a Q s`

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates`

Differential data required only on the two open halves away from
the horizon. UV = r−h determines the other coordinate derivative.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (M a Q h T : ℝ) (r j w U V : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Rates (M a Q h T : ℝ) (r j w U V : ℝ → ℝ) : Prop where
  product : ∀ᶠ t in 𝓝[<] T, U t * V t = r t - h
  velocity : ∀ᶠ t in 𝓝[<] T, r t ≠ h →
    DifferentiableAt ℝ U t ∧ DifferentiableAt ℝ V t ∧
    logRate V t = g.speed M a Q h (r t) (j t) (w t)
```

### `PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates.split`

Recover both rates on the final horizon-free interval.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Integrals.Rates.split {M a Q h T : ℝ} {r j w U V : ℝ → ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} (v : g.Rates M a Q h T r j w U V)
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (m : g.Motion M a Q T r j w)
  (hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ h)
  (ho : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t + h - 2 * M ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.live T U ∧
    PhyslibElectromagnetism.Curved.Kruskal.live T V ∧
      ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T),
        PhyslibElectromagnetism.Curved.Kruskal.logRate U t =
            j t * ((w t - g.P a Q (r t)) / (2 * (r t - h)) - g.rest M a Q h (r t) (j t) (w t)) ∧
          PhyslibElectromagnetism.Curved.Kruskal.logRate V t =
            j t * ((w t + g.P a Q (r t)) / (2 * (r t - h)) + g.rest M a Q h (r t) (j t) (w t))
```

Hypotheses:

- `v : g.Rates M a Q h T r j w U V`
- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `m : g.Motion M a Q T r j w`
- `hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t ≠ h`
- `ho : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), r t + h - 2 * M ≠ 0`
