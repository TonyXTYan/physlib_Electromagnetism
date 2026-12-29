# Kerr–Newman electromagnetic stress in the cosine chart

Module `PhyslibElectromagnetism.Curved.RotatingStress`, source [`PhyslibElectromagnetism/Curved/RotatingStress.lean`](../../../PhyslibElectromagnetism/Curved/RotatingStress.lean).

Use the potential and inverse metric of `Curved.Rotating`, with coordinates
(t,r,u,φ), u = cos θ, signature (−,+,+,+), Gaussian electromagnetic units
and G = c = 1. The independent electromagnetic calculation fixes the source
that the Ricci tensor must match. On a regular chart, Σ, Δ and 1−u² are
nonzero. For example r = 4, M = Q = a = 1 and u = 0 meet these conditions.

### `PhyslibElectromagnetism.Curved.Rotating.metric`

Covariant Kerr–Newman metric in the cosine chart.

```lean
def PhyslibElectromagnetism.Curved.Rotating.metric (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def metric (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block ((a^2*Y-D)/S) (-a*Y*(B-D)/S) (Y*(B^2-a^2*D*Y)/S) (S/D) (S/Y)
```

### `PhyslibElectromagnetism.Curved.Rotating.ricciTarget`

Covariant Ricci components required by the electromagnetic source
in Einstein's equations with zero cosmological constant.

```lean
def PhyslibElectromagnetism.Curved.Rotating.ricciTarget (M a Q : ℝ) (x : SpaceTime) :
  PhyslibElectromagnetism.Curved.Tensor
```

Definition:

```lean
def ricciTarget (M a Q : ℝ) (x : SpaceTime 3) : Tensor :=
  let S := weight a x
  let D := delta M a Q (x R₁)
  let B := x R₁ ^ 2 + a^2
  let Y := 1 - x U₂ ^ 2
  block (Q^2*(D+a^2*Y)/S^3) (-Q^2*a*Y*(D+B)/S^3)
    (Q^2*Y*(B^2+a^2*D*Y)/S^3) (-Q^2/(S*D)) (Q^2/(S*Y))
```

### `PhyslibElectromagnetism.Curved.Rotating.metric_symm`

Symmetry of the covariant components, including the tφ entry.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.metric_symm (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Rotating.metric M a Q x i j =
    PhyslibElectromagnetism.Curved.Rotating.metric M a Q x j i
```

### `PhyslibElectromagnetism.Curved.Rotating.inverse_symm`

Symmetry of the contravariant components.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.inverse_symm (M a Q : ℝ) (x : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x i j =
    PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x j i
```

### `PhyslibElectromagnetism.Curved.Rotating.metric_inverse`

Inverse metric identity throughout the regular chart, including a
regular stationary limit surface. No division by gₜₜ occurs.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.metric_inverse {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x i k *
        PhyslibElectromagnetism.Curved.Rotating.metric M a Q x k j =
    if i = j then 1 else 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.inverse_metric`

The inverse also contracts in the opposite order.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.inverse_metric {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      PhyslibElectromagnetism.Curved.Rotating.metric M a Q x i k *
        PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x k j =
    if i = j then 1 else 0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.stress_trace`

The full inverse-metric contraction of Maxwell stress vanishes for
every field, hence in particular for the Kerr–Newman potential.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.stress_trace {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (F : PhyslibElectromagnetism.Curved.Tensor) :
  ∑ i,
      ∑ j,
        PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x i j *
          PhyslibElectromagnetism.Curved.stress
            (PhyslibElectromagnetism.Curved.Rotating.metric M a Q x)
            (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x) F i j =
    0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.profile_norm`

The radial electric and magnetic profiles satisfy E²+B² = Q²/Σ².

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.profile_norm {a : ℝ} {x : SpaceTime} (Q : ℝ)
  (h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0) :
  PhyslibElectromagnetism.Curved.Rotating.electric a Q (x.val 3 (Sum.inr 0)) (x.val 3 (Sum.inr 1)) ^
        2 +
      PhyslibElectromagnetism.Curved.Rotating.magnetic a Q (x.val 3 (Sum.inr 0))
          (x.val 3 (Sum.inr 1)) ^
        2 =
    Q ^ 2 / PhyslibElectromagnetism.Curved.Rotating.weight a x ^ 2
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Rotating.weight a x ≠ 0`

### `PhyslibElectromagnetism.Curved.Rotating.shape`

Common shape of the mixed stress density for the electric and magnetic profiles.

```lean
def PhyslibElectromagnetism.Curved.Rotating.shape (a B Y : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def shape (a B Y : ℝ) (i j : Idx) :=
  if i = T₀ then if j = T₀ then -(B+a^2*Y) else if j = P₃ then 2*a*B*Y else 0
  else if i = P₃ then if j = T₀ then -2*a else if j = P₃ then B+a^2*Y else 0
  else if i = R₁ ∧ j = R₁ then -(B-a^2*Y) else if i = U₂ ∧ j = U₂ then B-a^2*Y else 0
```

### `PhyslibElectromagnetism.Curved.Rotating.mixed_profile`

The mixed stress density of the aligned two-form is independent of Δ.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.mixed_profile (a B Y f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  2 *
      PhyslibElectromagnetism.Curved.mixed
        (PhyslibElectromagnetism.Curved.Rotating.mixed (-B * f) (-a * Y * b) (-a * f) (-b))
        (PhyslibElectromagnetism.Curved.Rotating.mixed f (a * b) (-a * Y * f) (-B * b)) i j =
    (f ^ 2 + b ^ 2) * PhyslibElectromagnetism.Curved.Rotating.shape a B Y i j
```

### `PhyslibElectromagnetism.Curved.Rotating.lower_mixed_stress`

Lowering the mixed stress density recovers the covariant source
for any symmetric inverse metric with both contraction identities.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.lower_mixed_stress (w : ℝ)
  (g gi F : PhyslibElectromagnetism.Curved.Tensor)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), gi i j = gi j i)
  (hgi : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, g i k * gi k j = if i = j then 1 else 0)
  (hig : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, gi i k * g k j = if i = j then 1 else 0)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      g i k *
        (2 *
          PhyslibElectromagnetism.Curved.mixed
            (fun m n => w * PhyslibElectromagnetism.Curved.raise gi F m n) F k j) =
    w * (8 * Real.pi * PhyslibElectromagnetism.Curved.stress g gi F i j)
```

Hypotheses:

- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), gi i j = gi j i`
- `hgi : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, g i k * gi k j = if i = j then 1 else 0`
- `hig : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), ∑ k, gi i k * g k j = if i = j then 1 else 0`

### `PhyslibElectromagnetism.Curved.Rotating.stress_eq`

All covariant components of the source, calculated from dA and the
inverse metric. This includes the energy flux associated with the tφ
component. The result needs no gravitational field equation.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.stress_eq {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  8 * Real.pi *
      PhyslibElectromagnetism.Curved.stress (PhyslibElectromagnetism.Curved.Rotating.metric M a Q x)
        (PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x)
        (PhyslibElectromagnetism.Curved.field
          (PhyslibElectromagnetism.Curved.Rotating.potential a Q) x)
        i j =
    PhyslibElectromagnetism.Curved.Rotating.ricciTarget M a Q x i j
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`

### `PhyslibElectromagnetism.Curved.Rotating.ricciTarget_trace`

Vanishing scalar curvature required by this electromagnetic source.

```lean
theorem PhyslibElectromagnetism.Curved.Rotating.ricciTarget_trace {M a Q : ℝ} {x : SpaceTime}
  (hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x) :
  ∑ i,
      ∑ j,
        PhyslibElectromagnetism.Curved.Rotating.inverse M a Q x i j *
          PhyslibElectromagnetism.Curved.Rotating.ricciTarget M a Q x i j =
    0
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Rotating.regular M a Q x`
