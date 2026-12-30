# Global plane propagation for the linearised system

Module `PhyslibElectromagnetism.Curved.MHDPropagation`, source [`PhyslibElectromagnetism/Curved/MHDPropagation.lean`](../../../PhyslibElectromagnetism/Curved/MHDPropagation.lean).

For arbitrary differentiable divergence-free data depending on n·x
construct the full solution by translating seven physical modes.
The Cauchy data and the two derivatives satisfy the original symmetric
principal equations. The coefficient frame and background are frozen
and the propagation normal is arbitrary.

### `PhyslibElectromagnetism.Curved.MHD.PlaneSolution`

Differential equation tested against every constant physical
amplitude. The state itself takes values in the Gauss subspace.

```lean
def PhyslibElectromagnetism.Curved.MHD.PlaneSolution (U : PhyslibElectromagnetism.Curved.MHD.Background)
  (n : PhyslibElectromagnetism.Curved.MHD.Vec)
  (f : ℝ → ℝ → ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)) : Prop
```

Definition:

```lean
def PlaneSolution (U : Background) (n : Vec) (f : ℝ → ℝ → Transverse n) : Prop :=
  ∀ t x, ∃ u v : Transverse n,
    HasDerivAt (fun s => f s x) u t ∧ HasDerivAt (f t) v x ∧
    ∀ D, energy U D (decode u.val) + transport U n D (decode v.val) = 0
```

### `PhyslibElectromagnetism.Curved.MHD.propagate`

Evolution in characteristic coordinates.

```lean
def PhyslibElectromagnetism.Curved.MHD.propagate {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (b : Module.Basis (Fin 7) ℝ ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)) (σ : Fin 7 → ℝ)
  (g : ℝ → ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)) (t x : ℝ) :
  ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)
```

Definition:

```lean
def propagate (b : Module.Basis (Fin 7) ℝ (Transverse n)) (σ : Fin 7 → ℝ)
    (g : ℝ → Transverse n) (t x : ℝ) :=
  ∑ i, b.coord i (g (x - σ i * t)) • b i
```

### `PhyslibElectromagnetism.Curved.MHD.plane_evolution`

The frozen three-dimensional principal system admits a global plane
evolution for arbitrary differentiable Gauss data. Equality of data in
the past light interval implies equality at the event.

```lean
theorem PhyslibElectromagnetism.Curved.MHD.plane_evolution {n : PhyslibElectromagnetism.Curved.MHD.Vec}
  (U : PhyslibElectromagnetism.Curved.MHD.Background) (hn : n ⬝ᵥ n = 1) :
  ∃ run,
    (∀ (g : ℝ → ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)) (x : ℝ), run g 0 x = g x) ∧
      (∀ (g : ℝ → ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)),
          Differentiable ℝ g → PhyslibElectromagnetism.Curved.MHD.PlaneSolution U n (run g)) ∧
        ∀ (g h : ℝ → ↥(PhyslibElectromagnetism.Curved.MHD.Transverse n)) (t x : ℝ),
          Set.EqOn g h (Set.Icc (x - |t|) (x + |t|)) → run g t x = run h t x
```

Hypotheses:

- `hn : n ⬝ᵥ n = 1`
