# Stress, energy and momentum balance

Module `PhyslibElectromagnetism.Curved.Balance`, source [`PhyslibElectromagnetism/Curved/Balance.lean`](../../../PhyslibElectromagnetism/Curved/Balance.lean).

For the mixed tensor density the derivative of the geometry enters only
through the constitutive map F ↦ √(−g) F raised. Retaining that term
allows for a time-dependent background. In a cyclic coordinate it
vanishes and the field loses precisely the Lorentz force on the sources.

### `PhyslibElectromagnetism.Curved.mixed`

Scaled mixed stress density 4π w Tⁱⱼ, with H = w F raised.

```lean
def PhyslibElectromagnetism.Curved.mixed (H F : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def mixed (H F : Tensor) (i j : Idx) : ℝ :=
  (∑ k, H i k * F j k) - if i = j then (∑ a, ∑ b, H a b * F a b) / 4 else 0
```

### `PhyslibElectromagnetism.Curved.traceless`

Maxwell's mixed stress is trace free in four dimensions.

```lean
theorem PhyslibElectromagnetism.Curved.traceless (H F : PhyslibElectromagnetism.Curved.Tensor) :
  ∑ i, PhyslibElectromagnetism.Curved.mixed H F i i = 0
```

### `PhyslibElectromagnetism.Curved.mixed_stress`

The mixed density agrees with the stress tensor obtained from the
metric variation, for a symmetric inverse metric gi with gi g = 1.

```lean
theorem PhyslibElectromagnetism.Curved.mixed_stress (w : ℝ) (g gi F : PhyslibElectromagnetism.Curved.Tensor)
  (i j : PhyslibElectromagnetism.Curved.Idx)
  (hs : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), gi a b = gi b a)
  (hinv :
    ∀ (a b : PhyslibElectromagnetism.Curved.Idx), ∑ c, gi a c * g c b = if a = b then 1 else 0) :
  PhyslibElectromagnetism.Curved.mixed
      (fun a b => w * PhyslibElectromagnetism.Curved.raise gi F a b) F i j =
    4 * Real.pi * w * ∑ k, gi i k * PhyslibElectromagnetism.Curved.stress g gi F k j
```

Hypotheses:

- `hs : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), gi a b = gi b a`
- `hinv : ∀ (a b : PhyslibElectromagnetism.Curved.Idx), ∑ c, gi a c * g c b = if a = b then 1 else 0`

### `PhyslibElectromagnetism.Curved.geometryWork`

Coordinate work of the geometry on the mixed stress density.
H and F must be differentiated separately in nonstationary coordinates.

```lean
def PhyslibElectromagnetism.Curved.geometryWork
  (H F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor) (x : SpaceTime)
  (j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def geometryWork (H F : SpaceTime 3 → Tensor) (x : SpaceTime 3) (j : Idx) : ℝ :=
  ((∑ i, ∑ k, H x i k * ∂_ j (fun y => F y i k) x) -
    (∑ i, ∑ k, ∂_ j (fun y => H y i k) x * F x i k)) / 4
```

### `PhyslibElectromagnetism.Curved.balance`

Product rule and the homogeneous equation give all four local balance
laws for smooth two-forms and their antisymmetric flux densities.

```lean
theorem PhyslibElectromagnetism.Curved.balance {F H : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {x : SpaceTime} (hc : PhyslibElectromagnetism.Curved.closed F x)
  (hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i)
  (hH : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), H x i k = -H x k i)
  (df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x)
  (dh : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => H y i k) x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.divergence
      (fun y => PhyslibElectromagnetism.Curved.mixed (H y) (F y)) x j =
    ∑ k, PhyslibElectromagnetism.Curved.divergence H x k * F x j k +
      PhyslibElectromagnetism.Curved.geometryWork H F x j
```

Hypotheses:

- `hc : PhyslibElectromagnetism.Curved.closed F x`
- `hs : ∀ (y : SpaceTime) (i j : PhyslibElectromagnetism.Curved.Idx), F y i j = -F y j i`
- `hH : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), H x i k = -H x k i`
- `df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x`
- `dh : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => H y i k) x`

### `PhyslibElectromagnetism.Curved.balance_of_action`

Energy and momentum exchange from the action. For a force-free current
only the coordinate work term remains. All terms use the same event x.

```lean
theorem PhyslibElectromagnetism.Curved.balance_of_action {x : SpaceTime} {U : Set SpaceTime}
  {w : SpaceTime → ℝ} {gi : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {A J : SpaceTime → PhyslibElectromagnetism.Curved.Form}
  (hr :
    PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (ha : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J)
  (hx : x ∈ U) (hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x)
  (j : PhyslibElectromagnetism.Curved.Idx) :
  have F := PhyslibElectromagnetism.Curved.field A;
  have H := PhyslibElectromagnetism.Curved.flux w gi F;
  PhyslibElectromagnetism.Curved.divergence
      (fun y => PhyslibElectromagnetism.Curved.mixed (H y) (F y)) x j =
    -(4 * Real.pi) * w x * ∑ k, F x j k * J x k +
      PhyslibElectromagnetism.Curved.geometryWork H F x j
```

Hypotheses:

- `hr : PhyslibElectromagnetism.Curved.RegularAction U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `ha : PhyslibElectromagnetism.Curved.stationary U w gi (PhyslibElectromagnetism.Curved.field A) J`
- `hx : x ∈ U`
- `hd : ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContDiffAt ℝ 2 (fun y => A y i) x`

### `PhyslibElectromagnetism.Curved.cyclic_work`

In a cyclic coordinate the work of the geometry vanishes. It suffices
that the first derivatives of the inverse metric and volume in that
coordinate vanish at the event. Other coordinate dependence is allowed.

```lean
theorem PhyslibElectromagnetism.Curved.cyclic_work {F : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  {x : SpaceTime} {w : SpaceTime → ℝ} {gi : SpaceTime → PhyslibElectromagnetism.Curved.Tensor}
  (j : PhyslibElectromagnetism.Curved.Idx)
  (hs : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), gi x i k = gi x k i)
  (df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x)
  (dg : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => gi y i k) x)
  (dw : DifferentiableAt ℝ w x) (hw : SpaceTime.deriv j w x = 0)
  (hg : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv j (fun y => gi y i k) x = 0) :
  PhyslibElectromagnetism.Curved.geometryWork (PhyslibElectromagnetism.Curved.flux w gi F) F x j = 0
```

Hypotheses:

- `hs : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), gi x i k = gi x k i`
- `df : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => F y i k) x`
- `dg : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), DifferentiableAt ℝ (fun y => gi y i k) x`
- `dw : DifferentiableAt ℝ w x`
- `hw : SpaceTime.deriv j w x = 0`
- `hg : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), SpaceTime.deriv j (fun y => gi y i k) x = 0`
