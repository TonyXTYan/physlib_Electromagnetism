# Continuing canonical identities across coordinate poles

Module `PhyslibElectromagnetism.Curved.DenseOrbit`, source [`PhyslibElectromagnetism/Curved/DenseOrbit.lean`](../../../PhyslibElectromagnetism/Curved/DenseOrbit.lean).

The stationary equations may fail to be meaningful at an axis or
horizon. They suffice on a dense subset when the relevant real
quantities and their first derivatives extend continuously. The
extension argument recovers Carter conservation and the nonsingular
radial equations on the entire final interval.

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.COne`

Pointwise first-order regularity of a real coordinate.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Canonical.COne (f : ℝ → ℝ) (u : ℝ) : Prop
```

Definition:

```lean
def COne (f : ℝ → ℝ) (u : ℝ) := DifferentiableAt ℝ f u ∧ ContinuousAt (deriv f) u
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData`

Canonical data on a dense subset of a final interval, with
continuous first derivatives of r, w and the angular Carter expression.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (M a Q T : ℝ) (r j w K : ℝ → ℝ) : Prop
```

Definition:

```lean
structure DenseData (d : Data) (M a Q T : ℝ) (r j w K : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, COne r t ∧ COne w t ∧ COne K t ∧ ContinuousAt j t
  ordinary : ∀ᶠ t in 𝓝[<] T, ∃ᶠ s in 𝓝 t, At d M a Q s r j w K
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.conserved`

On the entire final segment K is constant, even across the
exceptional set. No sign of the polar momentum is imposed.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.conserved {M a Q : ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {T : ℝ} {r j w K : ℝ → ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K)
  (hm : 0 ≤ d.μ) : ∃ C, 0 ≤ C ∧ ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), K t = C
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K`
- `hm : 0 ≤ d.μ`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.radial`

Both radial differential equations and the mass-shell constraint
hold throughout the interval after extension by continuity.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.radial {M a Q : ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {T : ℝ} {r j w K : ℝ → ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K) {C : ℝ}
  (hc : ∀ᶠ (s : ℝ) in nhdsWithin T (Set.Iio T), K s = C) :
  ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T),
    HasDerivAt r (j t * w t) t ∧
      HasDerivAt w (j t * (d.integrals C).accel M a Q (r t)) t ∧
        w t ^ 2 = (d.integrals C).R M a Q (r t)
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K`
- `hc : ∀ᶠ (s : ℝ) in nhdsWithin T (Set.Iio T), K s = C`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Matching`

In the chosen spherical family, both signed coordinates are C¹
and their time origin is locally related to stationary time by the
integrated radial primitive wherever the stationary data are regular.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Canonical.Matching.{u_1} {E : Type u_1} {I : Set ℝ}
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (M a Q h T : ℝ) (r j w K : ℝ → ℝ)
  (f : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I → E) (γ : ℝ → E) : Prop
```

Definition:

```lean
def Matching (d : Data) (M a Q h T : ℝ) (r j w K : ℝ → ℝ)
    (f : Shell a h I → E) (γ : ℝ → E) :=
  ∀ z : ℝ → Shell a h I, (∀ᶠ t in 𝓝[<] T, f (z t) = γ t) →
    ∀ᶠ t in 𝓝[<] T, COne (Ucoord ∘ z) t ∧ COne (Vcoord ∘ z) t ∧
      (At d M a Q t r j w K → Exponential d M a Q h t r (Vcoord ∘ z))
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.rates`

Continuation of the signed rate to all points off the root in this
family, including isolated encounters with the rotation axis.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData.rates.{u_1} {M a Q h : ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {T : ℝ} {r j w K : ℝ → ℝ}
  {E : Type u_1} {I : Set ℝ} {γ : ℝ → E}
  {f : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I → E}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K)
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hm : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Matching d M a Q h T r j w K f γ)
  (hr :
    ∀ (t : ℝ) (y : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I),
      f y = γ t →
        r t =
          PhyslibElectromagnetism.Curved.Kruskal.radius h
            (PhyslibElectromagnetism.Curved.Kruskal.base y))
  (ho : ∀ x ∈ I, x + h - 2 * M ≠ 0) (hj : ∀ (t : ℝ), 0 < j t) {C : ℝ}
  (hc : ∀ᶠ (s : ℝ) in nhdsWithin T (Set.Iio T), K s = C) :
  PhyslibElectromagnetism.Curved.Kruskal.obeys M a Q h T (d.integrals C) r j w f γ
```

Hypotheses:

- `z : PhyslibElectromagnetism.Curved.Kruskal.Canonical.DenseData d M a Q T r j w K`
- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hm : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Matching d M a Q h T r j w K f γ`
- `hr : ∀ (t : ℝ) (y : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I), f y = γ t → r t = PhyslibElectromagnetism.Curved.Kruskal.radius h (PhyslibElectromagnetism.Curved.Kruskal.base y)`
- `ho : ∀ x ∈ I, x + h - 2 * M ≠ 0`
- `hj : ∀ (t : ℝ), 0 < j t`
- `hc : ∀ᶠ (s : ℝ) in nhdsWithin T (Set.Iio T), K s = C`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory`

Canonical equations on a dense set in the tower. The angular
parameter can change charts. Only the regular scalar K and the Mino
velocity w need C¹ extensions across the exceptional set.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k)
  (d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data) (T : ℝ) (γ : ℝ → p.Spacetime)
  (w K : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Trajectory (p : Pair M a Q h k) (d : Data) (T : ℝ)
    (γ : ℝ → p.Spacetime) (w K : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t
  phase : DenseData d M a Q T (p.radial ∘ γ) (p.clock ∘ γ) w K
  outer : Matching d M a Q h T (p.radial ∘ γ) (p.clock ∘ γ) w K (Weld.left p.join.physical) γ
  inner : Matching d M a Q k T (p.radial ∘ γ) (p.clock ∘ γ) w K (Weld.right p.join.physical) γ
```

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory.separate`

Carter's constant, both radial equations and the two horizon
rate laws follow from the ordinary Hamilton equations by continuity.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory.separate {M a Q h : ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {T : ℝ} {w K : ℝ → ℝ} {k : ℝ}
  {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k} {γ : ℝ → p.Spacetime}
  (v : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory p d T γ w K) (hm : 0 ≤ d.μ) :
  ∃ C, 0 ≤ C ∧ (∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), K t = C) ∧ p.Orbit (d.integrals C) T γ w
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `v : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory p d T γ w K`
- `hm : 0 ≤ d.μ`

### `PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory.endpoint`

A timelike Hamiltonian trajectory cannot acquire a new endpoint
at finite affine time in a Hausdorff extension with a continuous
Ricci contraction. The spacetime charge must be nonzero. The test
charge is arbitrary, including the neutral geodesic case.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory.endpoint.{u_2} {M a Q h : ℝ}
  {d : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Data} {T : ℝ} {w K : ℝ → ℝ} {k : ℝ}
  {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k} {γ : ℝ → p.Spacetime} {Y : Type u_2}
  [TopologicalSpace Y] [T2Space Y]
  (v : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory p d T γ w K) (hq : Q ≠ 0)
  (hm : 0 < d.μ) {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
  (hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)) {S : Y → ℝ}
  (hs : ContinuousAt S y) (he : ∀ (z : p.Spacetime), S (F z) = p.invariant z) : y ∈ Set.range F
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `[T2Space Y]`
- `v : PhyslibElectromagnetism.Curved.Kruskal.Canonical.Trajectory p d T γ w K`
- `hq : Q ≠ 0`
- `hm : 0 < d.μ`
- `hF : Continuous F`
- `hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)`
- `hs : ContinuousAt S y`
- `he : ∀ (z : p.Spacetime), S (F z) = p.invariant z`
