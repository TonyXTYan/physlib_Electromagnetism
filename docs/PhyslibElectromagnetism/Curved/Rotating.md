# Source-free Maxwell equations on a rotating charged background

Module `PhyslibElectromagnetism.Curved.Rotating`, source [`PhyslibElectromagnetism/Curved/Rotating.lean`](../../../PhyslibElectromagnetism/Curved/Rotating.lean).

Take the Kerr–Newman inverse metric and potential of GRKit and EMKit
(js/maxwell.js), changing the polar coordinate to u = cos θ. Thus the
coordinate volume density is Σ and gᵘᵘ = (1−u²)/Σ. The chart (t,r,u,φ)
uses G = c = 1 and signature (−,+,+,+). Use −1 < u < 1, Σ > 0 and Δ ≠ 0.
For example M = Q = a = 1, r = 4, u = 0 is regular. The identities are
local in any such chart. No distributional sources at the ring are treated.

### `PhyslibElectromagnetism.Curved.Rotating.sigma`

Σ, in units of length squared.

```lean
def PhyslibElectromagnetism.Curved.Rotating.sigma (a r u : ℝ) : ℝ
```

Definition:

```lean
def sigma (a r u : ℝ) := r^2 + a^2*u^2
```

### `PhyslibElectromagnetism.Curved.Rotating.delta`

Δ in Boyer–Lindquist coordinates.

```lean
def PhyslibElectromagnetism.Curved.Rotating.delta (M a Q r : ℝ) : ℝ
```

Definition:

```lean
def delta (M a Q r : ℝ) := r^2 + a^2 - 2*M*r + Q^2
```

### `PhyslibElectromagnetism.Curved.Rotating.weight`

Coordinate volume factor in the cosine chart.

```lean
def PhyslibElectromagnetism.Curved.Rotating.weight (a : ℝ) (x : SpaceTime) : ℝ
```

Definition:

```lean
def weight (a : ℝ) (x : SpaceTime 3) := sigma a (x R₁) (x U₂)
```

### `PhyslibElectromagnetism.Curved.Rotating.regular`

Regular chart. Σ excludes the ring, Δ excludes both horizons.

```lean
def PhyslibElectromagnetism.Curved.Rotating.regular (M a Q : ℝ) (x : SpaceTime) : Prop
```

Definition:

```lean
def regular (M a Q : ℝ) (x : SpaceTime 3) : Prop :=
  weight a x ≠ 0 ∧ delta M a Q (x R₁) ≠ 0 ∧ 1 - x U₂ ^ 2 ≠ 0
```

### `PhyslibElectromagnetism.Curved.Rotating.block`

Sparse symmetric metric array with a single mixed tφ entry.

```lean
def PhyslibElectromagnetism.Curved.Rotating.block (tt tp pp rr uu : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def block (tt tp pp rr uu : ℝ) (i j : Idx) :=
  if i = T₀ then if j = T₀ then tt else if j = P₃ then tp else 0
  else if i = P₃ then if j = T₀ then tp else if j = P₃ then pp else 0
  else if i = R₁ ∧ j = R₁ then rr else if i = U₂ ∧ j = U₂ then uu else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.inverse`

The inverse Kerr–Newman metric. The mixed tφ entry remains finite
on a regular ergosurface because no component divides by gₜₜ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.inverse (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def inverse (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block (-(B^2-a^2*D*Y)/(S*D)) (-a*(B-D)/(S*D)) ((D-a^2*Y)/(S*D*Y)) (D/S) (Y/S)
```

### `PhyslibElectromagnetism.Curved.Rotating.timePart`

Temporal component of the potential.

```lean
def PhyslibElectromagnetism.Curved.Rotating.timePart (a Q r u : ℝ) : ℝ
```

Definition:

```lean
def timePart (a Q r u : ℝ) := -Q*r / sigma a r u
```

### `PhyslibElectromagnetism.Curved.Rotating.phiPart`

Azimuthal component of the potential.

```lean
def PhyslibElectromagnetism.Curved.Rotating.phiPart (a Q r u : ℝ) : ℝ
```

Definition:

```lean
def phiPart (a Q r u : ℝ) := -a*(1-u^2) * timePart a Q r u
```

### `PhyslibElectromagnetism.Curved.Rotating.potential`

Gauge potential −Qr/Σ (dt − a(1−u²)dφ).

```lean
def PhyslibElectromagnetism.Curved.Rotating.potential (a Q : ℝ) (x : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def potential (a Q : ℝ) (x : SpaceTime 3) (i : Idx) :=
  if i = T₀ then timePart a Q (x R₁) (x U₂)
  else if i = P₃ then phiPart a Q (x R₁) (x U₂) else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.electric`

The field profile Fᵣₜ.

```lean
def PhyslibElectromagnetism.Curved.Rotating.electric (a Q r u : ℝ) : ℝ
```

Definition:

```lean
def electric (a Q r u : ℝ) := Q*(r^2-a^2*u^2) / sigma a r u ^ 2
```

### `PhyslibElectromagnetism.Curved.Rotating.magnetic`

The magnetic profile −Fᵤφ/(r²+a²).

```lean
def PhyslibElectromagnetism.Curved.Rotating.magnetic (a Q r u : ℝ) : ℝ
```

Definition:

```lean
def magnetic (a Q r u : ℝ) := 2*a*Q*r*u / sigma a r u ^ 2
```

### `PhyslibElectromagnetism.Curved.Rotating.entries`

The (r,u) by (t,φ) block, zero outside this block.

```lean
def PhyslibElectromagnetism.Curved.Rotating.entries (rt ut rp up : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def entries (rt ut rp up : ℝ) (i j : Idx) :=
  if i = R₁ then if j = T₀ then rt else if j = P₃ then rp else 0
  else if i = U₂ then if j = T₀ then ut else if j = P₃ then up else 0 else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.mixed`

Antisymmetric tensor with the four indicated entries.

```lean
def PhyslibElectromagnetism.Curved.Rotating.mixed (rt ut rp up : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def mixed (rt ut rp up : ℝ) (i j : Idx) :=
  entries rt ut rp up i j - entries rt ut rp up j i
```

### `PhyslibElectromagnetism.Curved.Rotating.homogeneous`

Homogeneous Maxwell equations follow from the C² potential wherever
Σ is nonzero.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.homogeneous {a : ℝ} {x : SpaceTime} (Q : ℝ)
  (h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0) :
  PhyslibElectromagnetism.Curved.closed
    (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q)) x
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0`

### `PhyslibElectromagnetism.Curved.Rotating.field_eq`

Direct differentiation of A in both noncyclic directions.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.field_eq {a : ℝ} {x : SpaceTime} (Q : ℝ)
  (h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0) :
  have f :=
    PhyslibElectromagnetism.Curved.Rotating.electric a Q (x.val 3 (Sum.inr 0))
      (x.val 3 (Sum.inr 1));
  have b :=
    PhyslibElectromagnetism.Curved.Rotating.magnetic a Q (x.val 3 (Sum.inr 0))
      (x.val 3 (Sum.inr 1));
  PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x =
    PhyslibElectromagnetism.Curved.Rotating.mixed f (a * b) (-a * (1 - x.val 3 (Sum.inr 1) ^ 2) * f)
      (-(x.val 3 (Sum.inr 0) ^ 2 + a ^ 2) * b)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0`

### `PhyslibElectromagnetism.Curved.Rotating.density`

The four nonzero components of Σ Fⁱʲ. All dependence on Δ cancels,
even for a general mass parameter.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.density {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  have f :=
    PhyslibElectromagnetism.Curved.Rotating.electric a Q (x.val 3 (Sum.inr 0))
      (x.val 3 (Sum.inr 1));
  have b :=
    PhyslibElectromagnetism.Curved.Rotating.magnetic a Q (x.val 3 (Sum.inr 0))
      (x.val 3 (Sum.inr 1));
  PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
      (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x =
    PhyslibElectromagnetism.Curved.Rotating.mixed (-(x.val 3 (Sum.inr 0) ^ 2 + a ^ 2) * f)
      (-a * (1 - x.val 3 (Sum.inr 1) ^ 2) * b) (-a * f) (-b)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.maxwell`

Both source-free Maxwell equations on a regular Kerr–Newman chart.
In the divergence equation the two nontrivial component cancellations
are between radial and polar derivatives.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.maxwell {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  PhyslibElectromagnetism.Curved.closed
      (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Rotating.potential a Q))
      x ∧
    ∀ (j : PhyslibElectromagnetism.Curved.Idx),
      PhyslibElectromagnetism.Curved.divergence
          (PhyslibElectromagnetism.Curved.flux (PhyslibElectromagnetism.Curved.Rotating.weight a)
            (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q)
            (PhyslibElectromagnetism.Curved.field
              (PhyslibElectromagnetism.Curved.Rotating.potential a Q)))
          x j =
        0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.volume`

The determinant of the inverse metric fixes the positive volume factor
as Σ on the regular chart.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.volume {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  (Matrix.of (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x)).det =
      -1 / PhyslibElectromagnetism.Curved.Rotating.weight a x ^ 2 ∧
    0 < PhyslibElectromagnetism.Curved.Rotating.weight a x
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.orbit_hamiltonian`

The same potential and inverse metric used in Maxwell's equations
give the charged orbit Hamiltonian. Under u = cos θ the polar covector
component changes by pθ = −sin θ pᵤ. Take 0 < θ < π in the physical chart.
The identity is algebraic and uses no division by a momentum.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.orbit_hamiltonian {x : SpaceTime} (M a Q q : ℝ)
  (p : PhyslibElectromagnetism.Curved.Form) {θ : ℝ} (hx : x.val 3 (Sum.inr 1) = Real.cos θ) :
  2 *
      PhyslibElectromagnetism.Curved.Charged.hamiltonian q
        (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x)
        (PhyslibElectromagnetism.Curved.Rotating.potential a Q x) p =
    PhyslibElectromagnetism.Curved.Orbits.ham M a Q q (-p (Sum.inl 0)) (p (Sum.inr 2))
      (x.val 3 (Sum.inr 0)) (p (Sum.inr 0)) θ (-Real.sin θ * p (Sum.inr 1))
```

Hypotheses:

- `hx : x.val 3 (Sum.inr 1) = Real.cos θ`
