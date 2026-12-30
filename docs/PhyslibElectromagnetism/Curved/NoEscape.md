# No finite regular escape for the separated equations

Module `PhyslibElectromagnetism.Curved.NoEscape`, source [`PhyslibElectromagnetism/Curved/NoEscape.lean`](../../../PhyslibElectromagnetism/Curved/NoEscape.lean).

For nonzero charge a continuous finite Ricci square at a hypothetical
endpoint bounds the reciprocal of Σ. The radial equations then force
the radius and momentum to approach finite values. Choose the family
containing that limiting radius. Continuity fixes its level and the
signed rate estimates give compactness of the final segment.

The hypotheses are the separated equations of motion. We make no
assumption of bounded coordinates, finitely many horizon crossings
or existence of limits for the angles. The theorem does not assume
that an arbitrary topological extension supplies such a trajectory.

### `PhyslibElectromagnetism.Curved.Kruskal.Ucoord`

The U coordinate on a spherical family.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Ucoord {a h : ℝ} {I : Set ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) : ℝ
```

Definition:

```lean
def Ucoord (z : Shell a h I) := z.val.2.1.2
```

### `PhyslibElectromagnetism.Curved.Kruskal.Vcoord`

The V coordinate on a spherical family.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.Vcoord {a h : ℝ} {I : Set ℝ}
  (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I) : ℝ
```

Definition:

```lean
def Vcoord (z : Shell a h I) := z.val.2.1.1
```

### `PhyslibElectromagnetism.Curved.Kruskal.end_box`

A bounded level and finite limits for both coordinate magnitudes
place the final segment in a single bounded box.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.end_box {a h T : ℝ} {I : Set ℝ}
  {z : ℝ → PhyslibElectromagnetism.Curved.Kruskal.Shell a h I} {n : ℤ}
  (hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), (↑(z t)).1 = n)
  (he :
    PhyslibElectromagnetism.Curved.Kruskal.ends T
      (PhyslibElectromagnetism.Curved.Kruskal.Ucoord ∘ z)
      (PhyslibElectromagnetism.Curved.Kruskal.Vcoord ∘ z)) :
  ∃ N B,
    ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), ↑(z t) ∈ PhyslibElectromagnetism.Curved.Kruskal.box N B
```

Hypotheses:

- `hn : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), (↑(z t)).1 = n`
- `he : PhyslibElectromagnetism.Curved.Kruskal.ends T (PhyslibElectromagnetism.Curved.Kruskal.Ucoord ∘ z) (PhyslibElectromagnetism.Curved.Kruskal.Vcoord ∘ z)`

### `PhyslibElectromagnetism.Curved.Kruskal.obeys`

A final segment with a fixed chart family. The differential
equations are required only sufficiently close to the endpoint.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.obeys.{u_1} {I : Set ℝ} {E : Type u_1} (M a Q h T : ℝ)
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (r j w : ℝ → ℝ)
  (f : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I → E) (γ : ℝ → E) : Prop
```

Definition:

```lean
def obeys (M a Q h T : ℝ) (g : Integrals) (r j w : ℝ → ℝ)
    (f : Shell a h I → E) (γ : ℝ → E) :=
  ∀ z : ℝ → Shell a h I, (∀ᶠ t in 𝓝[<] T, f (z t) = γ t) →
    ∀ᶠ t in 𝓝[<] T, r t ≠ h →
      DifferentiableAt ℝ (Ucoord ∘ z) t ∧ DifferentiableAt ℝ (Vcoord ∘ z) t ∧
      logRate (Vcoord ∘ z) t = g.speed M a Q h (r t) (j t) (w t)
```

### `PhyslibElectromagnetism.Curved.Kruskal.family_endpoint`

Compactness argument for one complete family, including every
level and both axes.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.family_endpoint.{u_1, u_2} {M a Q h T : ℝ} {I : Set ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {r j w : ℝ → ℝ} {E : Type u_1}
  {Y : Type u_2} [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y] {γ : ℝ → E} {F : E → Y}
  {y : Y} {b d : ℝ} (hq : Q ≠ 0) (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hk : g.μ * h ^ 2 + g.K ≠ 0) (m : g.Motion M a Q T r j w)
  (hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds d))
  (hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds b)) (ho : b + h - 2 * M ≠ 0)
  (hi : I ∈ nhds b) {f : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I → E}
  (hf : Topology.IsOpenEmbedding f) (hc : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), ContinuousAt γ t)
  (ha : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), γ t ∈ Set.range f)
  (hd : PhyslibElectromagnetism.Curved.Kruskal.obeys M a Q h T g r j w f γ)
  (hs :
    ∀ (t : ℝ) (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I),
      f z = γ t →
        PhyslibElectromagnetism.Curved.Kruskal.radius h
              (PhyslibElectromagnetism.Curved.Kruskal.base z) =
            r t ∧
          j t =
            (PhyslibElectromagnetism.Curved.Kruskal.scale a h
                (PhyslibElectromagnetism.Curved.Kruskal.base z))⁻¹)
  (hF : Continuous F) (hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)) :
  y ∈ Set.range F
```

Hypotheses:

- `[T2Space Y]`
- `hq : Q ≠ 0`
- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hk : g.μ * h ^ 2 + g.K ≠ 0`
- `m : g.Motion M a Q T r j w`
- `hj : Filter.Tendsto j (nhdsWithin T (Set.Iio T)) (nhds d)`
- `hr : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds b)`
- `ho : b + h - 2 * M ≠ 0`
- `hi : I ∈ nhds b`
- `hf : Topology.IsOpenEmbedding f`
- `hc : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), ContinuousAt γ t`
- `ha : ∀ᶠ (t : ℝ) in nhdsWithin T (Set.Iio T), γ t ∈ Set.range f`
- `hd : PhyslibElectromagnetism.Curved.Kruskal.obeys M a Q h T g r j w f γ`
- `hs : ∀ (t : ℝ) (z : PhyslibElectromagnetism.Curved.Kruskal.Shell a h I), f z = γ t → PhyslibElectromagnetism.Curved.Kruskal.radius h (PhyslibElectromagnetism.Curved.Kruskal.base z) = r t ∧ j t = (PhyslibElectromagnetism.Curved.Kruskal.scale a h (PhyslibElectromagnetism.Curved.Kruskal.base z))⁻¹`
- `hF : Continuous F`
- `hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit`

The separated test-particle system on a final interval. Its
kinetic variables are r, w = Σ dr/dτ and the two signed exponential
coordinates in whichever family contains that interval. All angles
remain free subject to the equations through Σ. This class contains
the solutions of the full separated equations, and needs no polar
evolution assumption.

```lean
structure PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit {M a Q h k : ℝ}
  (p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k)
  (g : PhyslibElectromagnetism.Curved.Kruskal.Integrals) (T : ℝ) (γ : ℝ → p.Spacetime) (w : ℝ → ℝ) :
  Prop
```

Definition:

```lean
structure Orbit (p : Pair M a Q h k) (g : Integrals) (T : ℝ) (γ : ℝ → p.Spacetime)
    (w : ℝ → ℝ) : Prop where
  regular : ∀ᶠ t in 𝓝[<] T, ContinuousAt γ t
  radius : ∀ᶠ t in 𝓝[<] T, HasDerivAt (p.radial ∘ γ) (p.clock (γ t)*w t) t
  momentum : ∀ᶠ t in 𝓝[<] T, HasDerivAt w (p.clock (γ t)*g.accel M a Q (p.radial (γ t))) t
  energy : ∀ᶠ t in 𝓝[<] T, w t ^ 2 = g.R M a Q (p.radial (γ t))
  outer : obeys M a Q h T g (p.radial ∘ γ) (p.clock ∘ γ) w (Weld.left p.join.physical) γ
  inner : obeys M a Q k T g (p.radial ∘ γ) (p.clock ∘ γ) w (Weld.right p.join.physical) γ
```

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.radial_motion`

Angular bounds follow from the unit sphere constraint on the quotient.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.radial_motion {M a Q h k T : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {w : ℝ → ℝ}
  {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k} {γ : ℝ → p.Spacetime}
  (v : p.Orbit g T γ w) : g.Motion M a Q T (p.radial ∘ γ) (p.clock ∘ γ) w
```

Hypotheses:

- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `v : p.Orbit g T γ w`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.no_escape`

No finite affine endpoint of a nondegenerate separated trajectory
can be new in a Hausdorff extension if the Ricci contraction has a
finite limit. For nonzero charge this eliminates escape through
unbounded levels, unbounded signed coordinates and the ring at once.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.no_escape.{u_2} {M a Q h k T : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {w : ℝ → ℝ} {Y : Type u_2}
  [TopologicalSpace Y] [T2Space Y] {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k}
  {γ : ℝ → p.Spacetime} (v : p.Orbit g T γ w) (hq : Q ≠ 0) (hh : g.μ * h ^ 2 + g.K ≠ 0)
  (hk : g.μ * k ^ 2 + g.K ≠ 0) {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
  (hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)) {c : ℝ}
  (hc : Filter.Tendsto (p.invariant ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds c)) : y ∈ Set.range F
```

Hypotheses:

- `[T2Space Y]`
- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `v : p.Orbit g T γ w`
- `hq : Q ≠ 0`
- `hh : g.μ * h ^ 2 + g.K ≠ 0`
- `hk : g.μ * k ^ 2 + g.K ≠ 0`
- `hF : Continuous F`
- `hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)`
- `hc : Filter.Tendsto (p.invariant ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds c)`

### `PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.endpoint`

In particular all positive-mass separated trajectories with
nonnegative Carter constant are protected, for every particle charge
and for both signs of the radial momentum.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.Pair.Orbit.endpoint.{u_2} {M a Q h k T : ℝ}
  {g : PhyslibElectromagnetism.Curved.Kruskal.Integrals} {w : ℝ → ℝ} {Y : Type u_2}
  [TopologicalSpace Y] [T2Space Y] {p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k}
  {γ : ℝ → p.Spacetime} (v : p.Orbit g T γ w) (hq : Q ≠ 0) (hm : 0 < g.μ) (hk : 0 ≤ g.K)
  {F : p.Spacetime → Y} (hF : Continuous F) {y : Y}
  (hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)) {S : Y → ℝ}
  (hs : ContinuousAt S y) (he : ∀ (z : p.Spacetime), S (F z) = p.invariant z) : y ∈ Set.range F
```

Hypotheses:

- `[T2Space Y]`
- `p : PhyslibElectromagnetism.Curved.Kruskal.Pair M a Q h k`
- `v : p.Orbit g T γ w`
- `hq : Q ≠ 0`
- `hm : 0 < g.μ`
- `hk : 0 ≤ g.K`
- `hF : Continuous F`
- `hy : Filter.Tendsto (F ∘ γ) (nhdsWithin T (Set.Iio T)) (nhds y)`
- `hs : ContinuousAt S y`
- `he : ∀ (z : p.Spacetime), S (F z) = p.invariant z`
