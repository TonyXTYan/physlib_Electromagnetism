# The Smith–Will electrostatic self-force

Module `PhyslibElectromagnetism.Curved.SmithWill`, source [`PhyslibElectromagnetism/Curved/SmithWill.lean`](../../../PhyslibElectromagnetism/Curved/SmithWill.lean).

A test charge q is held at Schwarzschild radius b > 2M on the polar
axis of a neutral hole of mass M > 0. In Gaussian units with G = c = 1,
let the two sample points approach the particle from opposite sides
at equal increments of areal radius. At each sample take the regular
polar limit of the local static observer's radial force. The singular
terms in this average cancel. The remaining force is outward and equals
the force of the homogeneous correction selected by Gauss' law.

This is a specified static point-splitting prescription. It requires
neither a prescribed value at the source nor motion of the hole.

### `PhyslibElectromagnetism.Curved.Copson.localForce`

The measured radial force in the local static orthonormal frame.
The radial basis vector is √f ∂ᵣ and the observer has uᵗ = 1/√f.

```lean
def PhyslibElectromagnetism.Curved.Copson.localForce (M b q c r θ : ℝ) : ℝ
```

Definition:

```lean
def localForce (M b q c r θ : ℝ) : ℝ :=
  let x : SpaceTime 3 := ⟨fun i => if i = R₁ then r else if i = P₂ then θ else 0⟩
  let α := Real.sqrt ((schwarzschild M).metricFn r)
  q * α * field (potential M b q c) x R₁ T₀ * α⁻¹
```

### `PhyslibElectromagnetism.Curved.Copson.local_eq`

Static observers measure q Fᵣₜ. Time dilation cancels the conversion
of the radial covector component into physical units.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.local_eq {M b r : ℝ} (q c θ : ℝ) (hm : 0 < M) (hb : 2 * M < b)
  (hr : 2 * M < r) (hs : r ≠ b) :
  PhyslibElectromagnetism.Curved.Copson.localForce M b q c r θ =
    q * (PhyslibElectromagnetism.Curved.Copson.radial M b q c r (Real.cos θ) / r ^ 2)
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < r`
- `hs : r ≠ b`

### `PhyslibElectromagnetism.Curved.Copson.axis_limit`

The force on the source axis is the one-sided angular limit of
the off-axis field whenever the radius differs from b.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.axis_limit {M b r : ℝ} (q c : ℝ) (hm : 0 < M) (hb : 2 * M < b)
  (hr : 2 * M < r) (hs : r ≠ b) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.localForce M b q c r)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (PhyslibElectromagnetism.Curved.Copson.localForce M b q c r 0))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hr : 2 * M < r`
- `hs : r ≠ b`

### `PhyslibElectromagnetism.Curved.Copson.average`

Symmetric average of the two physical forces at radii b ± s.
At positive resolution neither sample is taken at the source.

```lean
def PhyslibElectromagnetism.Curved.Copson.average (M b q c s : ℝ) : ℝ
```

Definition:

```lean
def average (M b q c s : ℝ) :=
  (localForce M b q c (b+s) 0 + localForce M b q c (b-s) 0) / 2
```

### `PhyslibElectromagnetism.Curved.Copson.cancel`

The two inverse-square divergences cancel identically, before
the limit in the radial coordinate is taken.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.cancel {M b : ℝ} (q c : ℝ) (hm : 0 < M) (hb : 2 * M < b)
  {s : ℝ} (hs : 0 < s) (ht : s < b - 2 * M) :
  PhyslibElectromagnetism.Curved.Copson.average M b q c s =
    q ^ 2 / b * ((c + M) / (b + s) ^ 2 + (c - M) / (b - s) ^ 2) / 2
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hs : 0 < s`
- `ht : s < b - 2 * M`

### `PhyslibElectromagnetism.Curved.Copson.finite_part`

Radial finite part with arbitrary background charge. The value is
fixed by the homogeneous mode even though the raw fields diverge.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.finite_part {M b : ℝ} (q c : ℝ) (hm : 0 < M)
  (hb : 2 * M < b) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.average M b q c) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (q ^ 2 * c / b ^ 3))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.smith_will`

A neutral black hole selects the Smith–Will value q²M/b³.
The hypothesis on c is an inner flux, not a prescribed force.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.smith_will {M b r q c : ℝ} (hm : 0 < M) (hb : 2 * M < b)
  (hq : q ≠ 0) (hr : 2 * M < r) (hs : r < b)
  (h : PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = 0) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.average M b q c) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (q ^ 2 * M / b ^ 3)) ∧
    0 < q ^ 2 * M / b ^ 3
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
- `hq : q ≠ 0`
- `hr : 2 * M < r`
- `hs : r < b`
- `h : PhyslibElectromagnetism.Curved.Copson.enclosed M b q c r = 0`

### `PhyslibElectromagnetism.Curved.Copson.regular_potential`

The potential left after removing the Copson singular mode has a
direction-independent coincident limit qM/b². No value at coincidence
is required.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.regular_potential {M b : ℝ} (q : ℝ) (hm : 0 < M)
  (hb : 2 * M < b) :
  Filter.Tendsto
    (fun y =>
      PhyslibElectromagnetism.Curved.Copson.scalar M b q M y.1 y.2 -
        PhyslibElectromagnetism.Curved.Copson.scalar M b q 0 y.1 y.2)
    (nhdsWithin (b, 1) {(b, 1)}ᶜ) (nhds (q * M / b ^ 2))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`

### `PhyslibElectromagnetism.Curved.Copson.selfEnergy`

Electrostatic energy at infinity, half the charge times the regular
potential. The factor one half accounts for building up the source.

```lean
def PhyslibElectromagnetism.Curved.Copson.selfEnergy (M q b : ℝ) : ℝ
```

Definition:

```lean
def selfEnergy (M q b : ℝ) := q/2 * (q*M/b^2)
```

### `PhyslibElectromagnetism.Curved.Copson.work`

The derivative of the coincident regular energy agrees with the
negative of the independently computed point-splitting force.

```lean
theorem PhyslibElectromagnetism.Curved.Copson.work {M b : ℝ} (q : ℝ) (hm : 0 < M) (hb : 2 * M < b) :
  HasDerivAt (PhyslibElectromagnetism.Curved.Copson.selfEnergy M q) (-(q ^ 2 * M / b ^ 3)) b ∧
    Filter.Tendsto (PhyslibElectromagnetism.Curved.Copson.average M b q M)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-deriv (PhyslibElectromagnetism.Curved.Copson.selfEnergy M q) b))
```

Hypotheses:

- `hm : 0 < M`
- `hb : 2 * M < b`
