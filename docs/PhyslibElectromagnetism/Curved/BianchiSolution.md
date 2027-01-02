# The nonlinear Einstein–Maxwell–fluid initial-value problem

Module `PhyslibElectromagnetism.Curved.BianchiSolution`, source [`PhyslibElectromagnetism/Curved/BianchiSolution.lean`](../../../PhyslibElectromagnetism/Curved/BianchiSolution.lean).

On each proper-time interval, compare covariant equations in an
axisymmetric Bianchi I chart with the autonomous flow. In this sector
matter is comoving and neutral and the magnetic field points along the
symmetry axis. The input equations use total stress conservation,
baryon conservation, ideal induction and Einstein gravity with Λ = 0.
The material energy equation follows from total conservation. There
is no assumption of a separately conserved thermal energy density.

### `PhyslibElectromagnetism.Curved.Bianchi.balanced`

Material and electromagnetic stress satisfy the full covariant
balance law at an event. The potential is A = m x dy.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.balanced (γ : ℝ)
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (m : ℝ) (z : SpaceTime) : Prop
```

Definition:

```lean
def balanced (γ : ℝ) (f : ℝ → State) (m : ℝ) (z : SpaceTime 3) :=
  Gravity.conserved (chart f)
    (Magnetofluid.matter (chart f) comoving (lift f energy) (lift f (pressure γ)))
    (field (potential m)) z
```

### `PhyslibElectromagnetism.Curved.Bianchi.Solution`

Classical solution in the homogeneous sector. The speed variables
H and K are logarithmic derivatives. A single constant m specifies a
common potential for Maxwell's equations and total stress conservation.
The equations are tested throughout the open spacetime patch.

```lean
structure PhyslibElectromagnetism.Curved.Bianchi.Solution (γ : ℝ)
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (a b : ℝ) : Prop
```

Definition:

```lean
structure Solution (γ : ℝ) (f : ℝ → State) (a b : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Ioo a b)
  positive : ∀ s ∈ Ioo a b, Physical (f s)
  rates : ∀ s ∈ Ioo a b, Kinematic f s
  gravity : ∀ z ∈ patch a b, ∀ i j,
    (chart f).einsteinComp z i j = 8 * Real.pi * total γ (f (z T₀)) i j
  induction : ∀ z ∈ patch a b, closed (fun y => magnetic (f (y T₀))) z
  baryons : ∀ z ∈ patch a b,
    Magnetofluid.continuity (chart f) comoving (lift f (fun x => x 4)) z
  coupling : ∃ m, ∀ z ∈ patch a b, field (potential m) z = magnetic (f (z T₀)) ∧
    balanced γ f m z
```

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.maxwell`

The potential also obeys both the inhomogeneous field equations
with zero current and the compact Maxwell variational principle.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.maxwell
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {γ a b : ℝ}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b) :
  ∃ m,
    (PhyslibElectromagnetism.Curved.stationary (PhyslibElectromagnetism.Curved.Bianchi.patch a b)
        (PhyslibElectromagnetism.Curved.Gravity.weight
          (PhyslibElectromagnetism.Curved.Bianchi.chart f))
        (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
        (PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m))
        fun x x_1 => 0) ∧
      ∀ z ∈ PhyslibElectromagnetism.Curved.Bianchi.patch a b,
        PhyslibElectromagnetism.Curved.field (PhyslibElectromagnetism.Curved.Bianchi.potential m)
              z =
            PhyslibElectromagnetism.Curved.Bianchi.magnetic (f (z.val 3 (Sum.inl 0))) ∧
          PhyslibElectromagnetism.Curved.Plasma.force
                (PhyslibElectromagnetism.Curved.field
                  (PhyslibElectromagnetism.Curved.Bianchi.potential m) z)
                (PhyslibElectromagnetism.Curved.Magnetofluid.velocity
                  (PhyslibElectromagnetism.Curved.Bianchi.chart f)
                  PhyslibElectromagnetism.Curved.Bianchi.comoving z) =
              0 ∧
            ∀ (j : PhyslibElectromagnetism.Curved.Idx),
              PhyslibElectromagnetism.Curved.divergence
                  (PhyslibElectromagnetism.Curved.flux
                    (PhyslibElectromagnetism.Curved.Gravity.weight
                      (PhyslibElectromagnetism.Curved.Bianchi.chart f))
                    (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp
                    (PhyslibElectromagnetism.Curved.field
                      (PhyslibElectromagnetism.Curved.Bianchi.potential m)))
                  z j =
                0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`

### `PhyslibElectromagnetism.Curved.Bianchi.solution_iff`

Every classical solution satisfies the autonomous system and
every orbit with physical, constrained initial data solves the
covariant equations. No condition at a later time is imposed on the
Hamiltonian residual.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.solution_iff
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {γ a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) :
  PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b ↔
    PhyslibElectromagnetism.Curved.Bianchi.Physical (f t₀) ∧
      PhyslibElectromagnetism.Curved.Bianchi.constraint (f t₀) = 0 ∧
        ∀ t ∈ Set.Ioo a b, PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t
```

Hypotheses:

- `ht₀ : t₀ ∈ Set.Ioo a b`

### `PhyslibElectromagnetism.Curved.Bianchi.Solution.unique`

Uniqueness among solutions of the spacetime equations in this
sector, on the entire shared interval.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Solution.unique
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {γ a b t₀ : ℝ}
  {g : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  (hf : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b)
  (hg : PhyslibElectromagnetism.Curved.Bianchi.Solution γ g a b) (ht : t₀ ∈ Set.Ioo a b)
  (he : f t₀ = g t₀) : Set.EqOn f g (Set.Ioo a b)
```

Hypotheses:

- `hf : PhyslibElectromagnetism.Curved.Bianchi.Solution γ f a b`
- `hg : PhyslibElectromagnetism.Curved.Bianchi.Solution γ g a b`
- `ht : t₀ ∈ Set.Ioo a b`
- `he : f t₀ = g t₀`

### `PhyslibElectromagnetism.Curved.Bianchi.Flow.solution`

All constrained data in the ball of a locally Lipschitz flow solve
the covariant initial-value problem on its common time interval.
Use flow_exists to construct F, and Flow.joint for joint continuity.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Flow.solution
  {x : PhyslibElectromagnetism.Curved.Bianchi.State} {γ t₀ : ℝ}
  (F : PhyslibElectromagnetism.Curved.Bianchi.Flow γ x t₀)
  {y : PhyslibElectromagnetism.Curved.Bianchi.State} (hy : y ∈ Metric.closedBall x F.radius)
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical y)
  (hc : PhyslibElectromagnetism.Curved.Bianchi.constraint y = 0) :
  PhyslibElectromagnetism.Curved.Bianchi.Solution γ (F.run y) (t₀ - F.duration) (t₀ + F.duration)
```

Hypotheses:

- `hy : y ∈ Metric.closedBall x F.radius`
- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical y`
- `hc : PhyslibElectromagnetism.Curved.Bianchi.constraint y = 0`
