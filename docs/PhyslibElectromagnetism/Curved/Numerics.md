# Weighted staggered evolution on static diagonal metrics

Module `PhyslibElectromagnetism.Curved.Numerics`, source [`PhyslibElectromagnetism/Curved/Numerics.lean`](../../../PhyslibElectromagnetism/Curved/Numerics.lean).

Take the conventions of `Curved.Slice`. For a static orthogonal chart
ds² = −α²dt² + ∑ hᵢ²(dxⁱ)², the same positive multiplier converts D to E
and B to H at a given point. No spatial constancy is required. At staggered
locations allow different square-root weight operators on the two grids.
The curl and its transpose include the coordinate time step. They must be
adjoint for the actual boundary closure.

The error estimate compares any two histories, including a numerical
solution and samples of a continuum solution. Both can include sources.
Their increment mismatch includes all consistency and boundary errors.
The bound uses a strict uniform Courant margin and controls the weighted
fields. It does not assert consistency of arbitrary grid closures.

### `PhyslibElectromagnetism.Curved.Numerics.inverse`

Contravariant components of an orthogonal metric, lapse α and spatial
scale factors h.

```lean
def PhyslibElectromagnetism.Curved.Numerics.inverse (α : ℝ) (h : Fin 3 → ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def inverse (α : ℝ) (h : Fin 3 → ℝ) (i j : Idx) : ℝ :=
  if j = i then Sum.elim (fun _ => -(α^2)⁻¹) (fun k => (h k ^ 2)⁻¹) i else 0
```

### `PhyslibElectromagnetism.Curved.Numerics.weight`

Spatial multiplier from a flux density to its corresponding covector.

```lean
def PhyslibElectromagnetism.Curved.Numerics.weight (α : ℝ) (h : Fin 3 → ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
def weight (α : ℝ) (h : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  α * h i ^ 2 / (h 0 * h 1 * h 2)
```

### `PhyslibElectromagnetism.Curved.Numerics.weight_pos`

The coordinate weight is positive throughout the regular static chart.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.weight_pos {α : ℝ} {h : Fin 3 → ℝ} (ha : 0 < α)
  (hh : ∀ (i : Fin 3), 0 < h i) (i : Fin 3) :
  0 < PhyslibElectromagnetism.Curved.Numerics.weight α h i
```

Hypotheses:

- `ha : 0 < α`
- `hh : ∀ (i : Fin 3), 0 < h i`

### `PhyslibElectromagnetism.Curved.Numerics.constitutive`

At any event with these metric data, raising both indices and
multiplying by the volume density yields Eᵢ = cᵢ Dⁱ, Hᵢ = cᵢ Bⁱ
(no sum). For example α = hᵢ = 1 gives the vacuum Cartesian law.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.constitutive {α : ℝ} {h : Fin 3 → ℝ} {w : SpaceTime → ℝ}
  {gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor} {x : SpaceTime} (ha : 0 < α)
  (hh : ∀ (i : Fin 3), 0 < h i)
  (hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i)
  (hg : gi x = PhyslibElectromagnetism.Curved.Numerics.inverse α h)
  (hw : w x = α * (h 0 * h 1 * h 2)) (i : Fin 3) :
  PhyslibElectromagnetism.Curved.Slice.electric F i x =
      PhyslibElectromagnetism.Curved.Numerics.weight α h i *
        PhyslibElectromagnetism.Curved.Slice.displacement
          (PhyslibElectromagnetism.Curved.flux w gi F) i x ∧
    PhyslibElectromagnetism.Curved.Slice.axial (PhyslibElectromagnetism.Curved.flux w gi F) i x =
      PhyslibElectromagnetism.Curved.Numerics.weight α h i *
        PhyslibElectromagnetism.Curved.Slice.axial F i x
```

Hypotheses:

- `ha : 0 < α`
- `hh : ∀ (i : Fin 3), 0 < h i`
- `hs : ∀ (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
- `hg : gi x = PhyslibElectromagnetism.Curved.Numerics.inverse α h`
- `hw : w x = α * (h 0 * h 1 * h 2)`

### `PhyslibElectromagnetism.Curved.Numerics.Scheme`

Static square-root constitutive weights R and S, and the integrated
electric curl C with magnetic adjoint Q. For a diagonal chart use
pointwise multiplication by √cᵢ on the respective staggered grids.
The zero curl and matched real scalar couplings are admissible.

```lean
structure PhyslibElectromagnetism.Curved.Numerics.Scheme.{u_1, u_2} (X : Type u_1) (Y : Type u_2)
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
  Type (max u_1 u_2)
```

Definition:

```lean
structure Scheme (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  R : X →ₗ[ℝ] X
  S : Y →ₗ[ℝ] Y
  C : X →ₗ[ℝ] Y
  Q : Y →ₗ[ℝ] X
  rSymm : ∀ x z, ⟪R x, z⟫_ℝ = ⟪x, R z⟫_ℝ
  sSymm : ∀ y z, ⟪S y, z⟫_ℝ = ⟪y, S z⟫_ℝ
  adjoint : ∀ x y, ⟪C x, y⟫_ℝ = ⟪x, Q y⟫_ℝ
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.scaled`

The curl seen by the weighted fields.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Scheme.scaled.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (x : X) : Y
```

Definition:

```lean
def scaled (x : X) : Y := W.S (W.C (W.R x))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.amp`

Electric increment beyond the homogeneous update D' = D + Q S² B'.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Scheme.amp.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (d d' : X) (b' : Y) : X
```

Definition:

```lean
def amp (d d' : X) (b' : Y) : X := d' - d - W.Q (W.S (W.S b'))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.far`

Magnetic increment beyond the homogeneous update B' = B − C R² D.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Scheme.far.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (d : X) (b b' : Y) : Y
```

Definition:

```lean
def far (d : X) (b b' : Y) : Y := b' - b + W.C (W.R (W.R d))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.increments_sub`

The increments of an error history are the differences of the two
sets of increments, so common driving sources cancel.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.increments_sub.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (d d' u u' : X)
  (b b' v v' : Y) :
  W.amp (d - u) (d' - u') (b' - v') = W.amp d d' b' - W.amp u u' v' ∧
    W.far (d - u) (b - v) (b' - v') = W.far d b b' - W.far u v v'
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.energy`

Modified staggered energy of the coordinate densities.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Scheme.energy.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (d : X) (b : Y) : ℝ
```

Definition:

```lean
def energy (d : X) (b : Y) : ℝ := Yee.energy W.scaled (W.R d) (W.S b)
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.adj`

The weighted curl pair inherits adjointness from the bare grid curl
and symmetric weights.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.adj.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (x : X) (y : Y) :
  inner ℝ (W.scaled x) y = inner ℝ x (W.R (W.Q (W.S y)))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.work`

Exact balance for arbitrary forcing. This also applies to the
difference between computed and reference fields.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.work.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (d d' : X) (b b' : Y) :
  W.energy d' b' - W.energy d b =
    inner ℝ (W.R d' + W.R d) (W.R (W.amp d d' b')) + inner ℝ (W.S b' + W.S b) (W.S (W.far d b b'))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.radius`

Modified energy norm divided by the square root of the CFL margin.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Scheme.radius.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) (s : ℝ) (d : X) (b : Y) : ℝ
```

Definition:

```lean
def radius (s : ℝ) (d : X) (b : Y) : ℝ := Real.sqrt (W.energy d b / (1-s/2))
```

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.step`

One staggered step adds at most the weighted residual divided by
the CFL margin to the error radius. The estimate includes zero energy.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.step.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) {s : ℝ} (hs : 0 ≤ s) (hc : s < 2)
  (bound : ∀ (x : X), ‖W.scaled x‖ ≤ s * ‖x‖) (d d' : X) (b b' : Y) :
  (1 - s / 2) * W.radius s d' b' ≤
    (1 - s / 2) * W.radius s d b + (‖W.R (W.amp d d' b')‖ + ‖W.S (W.far d b b')‖)
```

Hypotheses:

- `hs : 0 ≤ s`
- `hc : s < 2`
- `bound : ∀ (x : X), ‖W.scaled x‖ ≤ s * ‖x‖`

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.estimate`

Global order p for both weighted fields at a finite time T. Here d
and b are errors in D and B. The initial error is bounded in the energy
radius and the two weighted increments are bounded at every step.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.estimate.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) {s : ℝ} (hs : 0 ≤ s) (hc : s < 2)
  (bound : ∀ (x : X), ‖W.scaled x‖ ≤ s * ‖x‖) (d : ℕ → X) (b : ℕ → Y) (N p : ℕ) {τ C₀ C T : ℝ}
  (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hT : ↑N * τ ≤ T) (initial : W.radius s (d 0) (b 0) ≤ C₀ * τ ^ p)
  (localError :
    ∀ m < N,
      ‖W.R (W.amp (d m) (d (m + 1)) (b (m + 1)))‖ + ‖W.S (W.far (d m) (b m) (b (m + 1)))‖ ≤
        C * τ ^ (p + 1)) :
  max ‖W.R (d N)‖ ‖W.S (b N)‖ ≤ (C₀ + T * C / (1 - s / 2)) * τ ^ p
```

Hypotheses:

- `hs : 0 ≤ s`
- `hc : s < 2`
- `bound : ∀ (x : X), ‖W.scaled x‖ ≤ s * ‖x‖`
- `hτ : 0 ≤ τ`
- `hC : 0 ≤ C`
- `hT : ↑N * τ ≤ T`
- `initial : W.radius s (d 0) (b 0) ≤ C₀ * τ ^ p`
- `localError : ∀ m < N, ‖W.R (W.amp (d m) (d (m + 1)) (b (m + 1)))‖ + ‖W.S (W.far (d m) (b m) (b (m + 1)))‖ ≤ C * τ ^ (p + 1)`

### `PhyslibElectromagnetism.Curved.Numerics.mode_error`

Concrete second-order convergence in coordinate time for a single
normalised singular mode of the weighted curl pair with frequency ω.
The exact pair is cos(ωt), −sin(ωt), with the magnetic value sampled
half a step earlier. The local consistency estimate is proved here.
This compares against the spatially discrete mode, without estimating
spatial truncation or assuming global separability of the metric.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.mode_error {ω τ T : ℝ} (hω : 0 ≤ ω) (hτ : 0 ≤ τ)
  (hc : ω * τ ≤ 1) (d b : ℕ → ℝ) (hd : d 0 = 1) (hb : b 0 = Real.sin (ω * τ / 2))
  (hf : ∀ (n : ℕ), b (n + 1) = b n - ω * τ * d n)
  (ha : ∀ (n : ℕ), d (n + 1) = d n + ω * τ * b (n + 1)) (N : ℕ) (hT : ↑N * τ ≤ T) :
  max |d N - Real.cos (↑N * (ω * τ))| |b N + Real.sin (↑N * (ω * τ) - ω * τ / 2)| ≤
    T * ω ^ 3 / 6 * τ ^ 2
```

Hypotheses:

- `hω : 0 ≤ ω`
- `hτ : 0 ≤ τ`
- `hc : ω * τ ≤ 1`
- `hd : d 0 = 1`
- `hb : b 0 = Real.sin (ω * τ / 2)`
- `hf : ∀ (n : ℕ), b (n + 1) = b n - ω * τ * d n`
- `ha : ∀ (n : ℕ), d (n + 1) = d n + ω * τ * b (n + 1)`
- `hT : ↑N * τ ≤ T`

### `PhyslibElectromagnetism.Curved.Numerics.Scheme.projection_error`

For any singular pair of the weighted curl, the modal projections of
the full staggered grid evolve by the scalar scheme. Thus the explicit
second-order error bound holds in this mode even in the presence of
other modes. The two initial projections specify the phase convention.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Scheme.projection_error.{u_1, u_2} {X : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] (W : PhyslibElectromagnetism.Curved.Numerics.Scheme X Y) {ω τ T : ℝ}
  (hω : 0 ≤ ω) (hτ : 0 ≤ τ) (hc : ω * τ ≤ 1) (u : X) (v : Y) (hu : W.scaled u = (ω * τ) • v)
  (hv : W.R (W.Q (W.S v)) = (ω * τ) • u) (d : ℕ → X) (b : ℕ → Y) (hd : inner ℝ (W.R (d 0)) u = 1)
  (hb : inner ℝ (W.S (b 0)) v = Real.sin (ω * τ / 2))
  (hf : ∀ (n : ℕ), b (n + 1) = b n - W.C (W.R (W.R (d n))))
  (ha : ∀ (n : ℕ), d (n + 1) = d n + W.Q (W.S (W.S (b (n + 1))))) (N : ℕ) (hT : ↑N * τ ≤ T) :
  max |inner ℝ (W.R (d N)) u - Real.cos (↑N * (ω * τ))|
      |inner ℝ (W.S (b N)) v + Real.sin (↑N * (ω * τ) - ω * τ / 2)| ≤
    T * ω ^ 3 / 6 * τ ^ 2
```

Hypotheses:

- `hω : 0 ≤ ω`
- `hτ : 0 ≤ τ`
- `hc : ω * τ ≤ 1`
- `hu : W.scaled u = (ω * τ) • v`
- `hv : W.R (W.Q (W.S v)) = (ω * τ) • u`
- `hd : inner ℝ (W.R (d 0)) u = 1`
- `hb : inner ℝ (W.S (b 0)) v = Real.sin (ω * τ / 2)`
- `hf : ∀ (n : ℕ), b (n + 1) = b n - W.C (W.R (W.R (d n)))`
- `ha : ∀ (n : ℕ), d (n + 1) = d n + W.Q (W.S (W.S (b (n + 1))))`
- `hT : ↑N * τ ≤ T`

### `PhyslibElectromagnetism.Curved.Numerics.converge`

Convergence under mesh refinement, allowing a different spatial grid
and different field spaces at each resolution. A common CFL margin,
bounded final times, vanishing step sizes, initial order p > 0 and
increment order p+1 suffice. The number of steps need not be bounded.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.converge.{u_1, u_2} {X : ℕ → Type u_1} {Y : ℕ → Type u_2}
  [(k : ℕ) → NormedAddCommGroup (X k)] [(k : ℕ) → InnerProductSpace ℝ (X k)]
  [(k : ℕ) → NormedAddCommGroup (Y k)] [(k : ℕ) → InnerProductSpace ℝ (Y k)]
  (W : (k : ℕ) → PhyslibElectromagnetism.Curved.Numerics.Scheme (X k) (Y k)) (d : (k : ℕ) → ℕ → X k)
  (b : (k : ℕ) → ℕ → Y k) (τ : ℕ → ℝ) (N : ℕ → ℕ) {s C₀ C T : ℝ} {p : ℕ} (hs : 0 ≤ s) (hc : s < 2)
  (bound : ∀ (k : ℕ) (x : X k), ‖(W k).scaled x‖ ≤ s * ‖x‖) (hp : p ≠ 0) (hτ : ∀ (k : ℕ), 0 ≤ τ k)
  (lim : Filter.Tendsto τ Filter.atTop (nhds 0)) (hC : 0 ≤ C) (hT : ∀ (k : ℕ), ↑(N k) * τ k ≤ T)
  (initial : ∀ (k : ℕ), (W k).radius s (d k 0) (b k 0) ≤ C₀ * τ k ^ p)
  (localError :
    ∀ (k m : ℕ),
      m < N k →
        ‖(W k).R ((W k).amp (d k m) (d k (m + 1)) (b k (m + 1)))‖ +
            ‖(W k).S ((W k).far (d k m) (b k m) (b k (m + 1)))‖ ≤
          C * τ k ^ (p + 1)) :
  Filter.Tendsto (fun k => max ‖(W k).R (d k (N k))‖ ‖(W k).S (b k (N k))‖) Filter.atTop (nhds 0)
```

Hypotheses:

- `hs : 0 ≤ s`
- `hc : s < 2`
- `bound : ∀ (k : ℕ) (x : X k), ‖(W k).scaled x‖ ≤ s * ‖x‖`
- `hp : p ≠ 0`
- `hτ : ∀ (k : ℕ), 0 ≤ τ k`
- `lim : Filter.Tendsto τ Filter.atTop (nhds 0)`
- `hC : 0 ≤ C`
- `hT : ∀ (k : ℕ), ↑(N k) * τ k ≤ T`
- `initial : ∀ (k : ℕ), (W k).radius s (d k 0) (b k 0) ≤ C₀ * τ k ^ p`
- `localError : ∀ (k m : ℕ), m < N k → ‖(W k).R ((W k).amp (d k m) (d k (m + 1)) (b k (m + 1)))‖ + ‖(W k).S ((W k).far (d k m) (b k m) (b k (m + 1)))‖ ≤ C * τ k ^ (p + 1)`

### `PhyslibElectromagnetism.Curved.Numerics.Samples`

Samples of a static diagonal metric, one scalar field component per
grid degree of freedom. Electric and magnetic samples need not coincide.

```lean
structure PhyslibElectromagnetism.Curved.Numerics.Samples.{u_1} (ι : Type u_1) : Type u_1
```

Definition:

```lean
structure Samples (ι : Type*) where
  lapse : ι → ℝ
  length : ι → Fin 3 → ℝ
  axis : ι → Fin 3
  positive : ∀ k, 0 < lapse k
  regular : ∀ k i, 0 < length k i
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.coeff`

Sampled constitutive coefficient cᵢ.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Samples.coeff.{u_1} {ι : Type u_1}
  (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι) (k : ι) : ℝ
```

Definition:

```lean
def coeff (A : Samples ι) (k : ι) := weight (A.lapse k) (A.length k) (A.axis k)
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.root`

Positive square root of the sampled metric multiplier.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Samples.root.{u_1} {ι : Type u_1}
  (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι) :
  EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι
```

Definition:

```lean
def root (A : Samples ι) : Grid ι →ₗ[ℝ] Grid ι where
  toFun z := WithLp.toLp 2 (fun k => Real.sqrt (A.coeff k) * z k)
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c u := by ext k; simp; ring
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.square`

Applying the square root twice recovers the true, unscaled constitutive
law at each sample.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Samples.square.{u_1} {ι : Type u_1}
  (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι) (z : EuclideanSpace ℝ ι) (k : ι) :
  (A.root (A.root z)).ofLp k = A.coeff k * z.ofLp k
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.field_values`

The algebraic weighted updates sample the electric and magnetic
covectors of the same spacetime field under the orthogonal metric law.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Samples.field_values.{u_1} {ι : Type u_1}
  (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι) (p : ι → SpaceTime) (w : SpaceTime → ℝ)
  (gi F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor)
  (hs : ∀ (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i)
  (hg :
    ∀ (k : ι), gi (p k) = PhyslibElectromagnetism.Curved.Numerics.inverse (A.lapse k) (A.length k))
  (hw : ∀ (k : ι), w (p k) = A.lapse k * (A.length k 0 * A.length k 1 * A.length k 2)) (k : ι) :
  have G := PhyslibElectromagnetism.Curved.flux w gi F;
  have D :=
    WithLp.toLp 2 fun l => PhyslibElectromagnetism.Curved.Slice.displacement G (A.axis l) (p l);
  have B := WithLp.toLp 2 fun l => PhyslibElectromagnetism.Curved.Slice.axial F (A.axis l) (p l);
  (A.root (A.root D)).ofLp k = PhyslibElectromagnetism.Curved.Slice.electric F (A.axis k) (p k) ∧
    (A.root (A.root B)).ofLp k = PhyslibElectromagnetism.Curved.Slice.axial G (A.axis k) (p k)
```

Hypotheses:

- `hs : ∀ (x : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F x i j = -F x j i`
- `hg : ∀ (k : ι), gi (p k) = PhyslibElectromagnetism.Curved.Numerics.inverse (A.lapse k) (A.length k)`
- `hw : ∀ (k : ι), w (p k) = A.lapse k * (A.length k 0 * A.length k 1 * A.length k 2)`

### `PhyslibElectromagnetism.Curved.Numerics.Samples.symmetric`

The sampled weight is self-adjoint in the Euclidean grid norm.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Samples.symmetric.{u_1} {ι : Type u_1} [Fintype ι]
  (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι) (u v : EuclideanSpace ℝ ι) :
  inner ℝ (A.root u) v = inner ℝ u (A.root v)
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.scheme`

Construct a weighted scheme from two grids of metric samples and
an adjoint pair of integrated curls.

```lean
def PhyslibElectromagnetism.Curved.Numerics.Samples.scheme.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι)
  (B : PhyslibElectromagnetism.Curved.Numerics.Samples κ)
  (C : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
  (Q : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι)
  (adj : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ), inner ℝ (C x) y = inner ℝ x (Q y)) :
  PhyslibElectromagnetism.Curved.Numerics.Scheme (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)
```

Definition:

```lean
def scheme : Scheme (Grid ι) (Grid κ) where
  R := A.root
  S := B.root
  C := C
  Q := Q
  rSymm := A.symmetric
  sSymm := B.symmetric
  adjoint := adj
```

### `PhyslibElectromagnetism.Curved.Numerics.Samples.courant`

Sufficient Courant bound from the two metric maxima and the bare
integrated curl norm. Require b·k·a < 2 for the convergence theorem.

```lean
theorem PhyslibElectromagnetism.Curved.Numerics.Samples.courant.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (A : PhyslibElectromagnetism.Curved.Numerics.Samples ι)
  (B : PhyslibElectromagnetism.Curved.Numerics.Samples κ)
  (C : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
  (Q : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι)
  (adj : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ), inner ℝ (C x) y = inner ℝ x (Q y))
  {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hA : ∀ (i : ι), A.coeff i ≤ a ^ 2)
  (hB : ∀ (i : κ), B.coeff i ≤ b ^ 2) (hC : ∀ (z : EuclideanSpace ℝ ι), ‖C z‖ ≤ k * ‖z‖)
  (u : EuclideanSpace ℝ ι) : ‖(A.scheme B C Q adj).scaled u‖ ≤ b * k * a * ‖u‖
```

Hypotheses:

- `adj : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ), inner ℝ (C x) y = inner ℝ x (Q y)`
- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hk : 0 ≤ k`
- `hA : ∀ (i : ι), A.coeff i ≤ a ^ 2`
- `hB : ∀ (i : κ), B.coeff i ≤ b ^ 2`
- `hC : ∀ (z : EuclideanSpace ℝ ι), ‖C z‖ ≤ k * ‖z‖`
