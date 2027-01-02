# A moving source in the reduced wave equation

Module `PhyslibElectromagnetism.Curved.NullWorldline`, source [`PhyslibElectromagnetism/Curved/NullWorldline.lean`](../../../PhyslibElectromagnetism/Curved/NullWorldline.lean).

Let A(σ) = t(σ) − x(σ) and B(σ) = t(σ) + x(σ), with x the tortoise
coordinate. Assume increasing null clocks with continuous inverses.
The construction uses only a finite source interval. A clock can be
extended outside this interval without affecting the field.

At a point displaced by r in tortoise distance on a slice of constant
time through the event τ, exactly one of the two past null cuts
limits the history. We derive this cut from the support of the Green
function, then differentiate the two one-sided representations.

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.position`

Source tortoise distance at parameter s.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.position (A B : ℝ ≃o ℝ) (s : ℝ) : ℝ
```

Definition:

```lean
def position (s : ℝ) := (B s - A s)/2
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.event`

The source location and both null offsets from the event at s
to a simultaneous observer displaced from the particle at τ.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.event (A B : ℝ ≃o ℝ) (τ : ℝ) (z : ℝ × ℝ) :
  PhyslibElectromagnetism.Curved.NullGreen.Point
```

Definition:

```lean
def event (z : ℝ × ℝ) : Point :=
  (position A B z.2, A τ - z.1 - A z.2, B τ + z.1 - B z.2)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut`

Earlier of the two intersections of the null lines with the source.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut (A B : ℝ ≃o ℝ) (τ r : ℝ) : ℝ
```

Definition:

```lean
def cut (r : ℝ) := min (A.symm (A τ-r)) (B.symm (B τ+r))
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.inside`

Unrestricted integrand on the causal side. The parameter k = 0
keeps the whole kernel, while k = 1 subtracts the direct wavefront.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.inside (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ) (τ k : ℝ)
  (z : ℝ × ℝ) : ℝ
```

Definition:

```lean
def inside (k : ℝ) (z : ℝ × ℝ) :=
  m z.2 / 2 * (riemann V (event A B τ z) - k)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.gradient`

Interior derivative at fixed source parameter.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.gradient (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ) (τ : ℝ)
  (z : ℝ × ℝ) : ℝ
```

Definition:

```lean
def gradient (z : ℝ × ℝ) :=
  m z.2 / 2 * (-du V (event A B τ z) + dv V (event A B τ z))
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal`

Weighted retarded history from parameter L through τ, with k
multiples of the direct part subtracted before integration.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ)
  (τ k L r : ℝ) : ℝ
```

Definition:

```lean
def signal (k L r : ℝ) :=
  ∫ s in L..τ, if 0 ≤ A τ-r-A s ∧ 0 ≤ B τ+r-B s then inside A B m V τ k (r,s) else 0
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil`

Integrated interior derivative evaluated on the source.

```lean
def PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ) (τ L : ℝ) : ℝ
```

Definition:

```lean
def recoil (L : ℝ) := ∫ s in L..τ, gradient A B m V τ (0,s)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.convolution`

The unsubtracted history is the actual convolution with the
retarded radial fundamental solution.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.convolution (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ)
  (τ L r : ℝ) :
  PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m V τ 0 L r =
    ∫ (s : ℝ) in L..τ,
      m s *
        PhyslibElectromagnetism.Curved.NullGreen.green V
          (PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B s) (A τ - r - A s)
          (B τ + r - B s)
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.no_future`

There are no contributions from source events after τ, even
when the observer is spatially displaced.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.no_future (A B : ℝ ≃o ℝ) (V : ℝ → ℝ) (τ r s : ℝ)
  (hs : τ < s) :
  PhyslibElectromagnetism.Curved.NullGreen.green V
      (PhyslibElectromagnetism.Curved.NullGreen.Worldline.position A B s) (A τ - r - A s)
      (B τ + r - B s) =
    0
```

Hypotheses:

- `hs : τ < s`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.past`

The null-cone support is exactly a parameter cutoff.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.past (A B : ℝ ≃o ℝ) (τ r s : ℝ) :
  0 ≤ A τ - r - A s ∧ 0 ≤ B τ + r - B s ↔
    s ≤ PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut A B τ r
```

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut_left`

The advanced-coordinate clock limits displacements towards the hole.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut_left (A B : ℝ ≃o ℝ) (τ : ℝ) {r : ℝ}
  (hr : r ≤ 0) : PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut A B τ r = B.symm (B τ + r)
```

Hypotheses:

- `hr : r ≤ 0`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut_right`

The retarded-coordinate clock limits outward displacements.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut_right (A B : ℝ ≃o ℝ) (τ : ℝ) {r : ℝ}
  (hr : 0 ≤ r) : PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut A B τ r = A.symm (A τ - r)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.active`

Near the particle the active portion of the integral runs from L
to the earlier null intersection, with no indicator in the integrand.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.active {τ L : ℝ} (A B : ℝ ≃o ℝ) (m V : ℝ → ℝ)
  (k : ℝ) (hL : L < τ) :
  ∀ᶠ (r : ℝ) in nhds 0,
    PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m V τ k L r =
      ∫ (s : ℝ) in L..PhyslibElectromagnetism.Curved.NullGreen.Worldline.cut A B τ r,
        PhyslibElectromagnetism.Curved.NullGreen.Worldline.inside A B m V τ k (r, s)
```

Hypotheses:

- `hL : L < τ`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.slopes`

The one-sided derivatives of the actual retarded signal. The two
terms independent of the interior history come from the light cone.
The clock rates i = dt/dσ − dx/dσ and j = dt/dσ + dx/dσ are positive
on a future timelike worldline.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.slopes {A B : ℝ ≃o ℝ} {m V : ℝ → ℝ}
  {τ L C i j : ℝ} (hv : Continuous V) (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C)
  (hm : Continuous m) (hL : L < τ) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ)
  (hi : 0 < i) (hj : 0 < j) (k : ℝ) :
  HasDerivWithinAt (PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m V τ k L)
      (PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B m V τ L +
        j⁻¹ * (m τ / 2 * (1 - k)))
      (Set.Iio 0) 0 ∧
    HasDerivWithinAt (PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m V τ k L)
      (PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B m V τ L +
        -i⁻¹ * (m τ / 2 * (1 - k)))
      (Set.Ioi 0) 0
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hm : Continuous m`
- `hL : L < τ`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hj : 0 < j`

### `PhyslibElectromagnetism.Curved.NullGreen.Worldline.subtract_direct`

Subtracting the universal direct response makes the two derivatives
agree. The derivative at the particle is exactly the integrated
interior field, with no endpoint term.

```lean
theorem PhyslibElectromagnetism.Curved.NullGreen.Worldline.subtract_direct {A B : ℝ ≃o ℝ} {m V : ℝ → ℝ}
  {τ L C i j : ℝ} (hv : Continuous V) (h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C)
  (hm : Continuous m) (hL : L < τ) (hA : HasDerivAt (⇑A) i τ) (hB : HasDerivAt (⇑B) j τ)
  (hi : 0 < i) (hj : 0 < j) :
  HasDerivAt (PhyslibElectromagnetism.Curved.NullGreen.Worldline.signal A B m V τ 1 L)
    (PhyslibElectromagnetism.Curved.NullGreen.Worldline.recoil A B m V τ L) 0
```

Hypotheses:

- `hv : Continuous V`
- `h : PhyslibElectromagnetism.Curved.NullGreen.Bounded V C`
- `hm : Continuous m`
- `hL : L < τ`
- `hA : HasDerivAt (⇑A) i τ`
- `hB : HasDerivAt (⇑B) j τ`
- `hi : 0 < i`
- `hj : 0 < j`
