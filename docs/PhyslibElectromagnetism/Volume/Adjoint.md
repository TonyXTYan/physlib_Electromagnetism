# Sensitivity of a finite electromagnetic evolution

Module `PhyslibElectromagnetism.Volume.Adjoint`, source [`PhyslibElectromagnetism/Volume/Adjoint.lean`](../../../PhyslibElectromagnetism/Volume/Adjoint.lean).

Use real E and impedance-scaled H in V/m on finite sets of unconstrained
degrees of freedom. At each step A maps electric variations to the
magnetic increment and B maps magnetic variations to the electric
increment, with the signs, material factors and step size included.
G is the direct change of the electric increment per dimensionless
material parameter at fixed updated magnetic field. Assume prescribed
sources independent of the parameter and fixed initial fields. All
weights, including quadrature, enter the observations. No assumption
of invertible propagation or time reversal is needed.

### `PhyslibElectromagnetism.Adjoint.electric_increment`

A fixed electric impulse b, divided by a differentiable relative
permittivity ε with nonzero value, has this directional derivative.
The result applies at fixed magnetic field.

```lean
theorem PhyslibElectromagnetism.Adjoint.electric_increment {ε : ℝ → ℝ} {x d : ℝ} (b : ℝ)
  (h : HasDerivAt ε d x) (hne : ε x ≠ 0) : HasDerivAt (fun t => b / ε t) (-(b / ε x) * d / ε x) x
```

Hypotheses:

- `h : HasDerivAt ε d x`
- `hne : ε x ≠ 0`

### `PhyslibElectromagnetism.Adjoint.step`

Transpose the linearised magnetic and electric kicks in reverse
order. u,v are field variations, p a material direction and l,m the
covectors on the new fields. Pairs use unweighted component sums.

```lean
theorem PhyslibElectromagnetism.Adjoint.step {E H P : Type} [Fintype E] [Fintype H] [Fintype P]
  (A : Matrix H E ℝ) (B : Matrix E H ℝ) (G : Matrix E P ℝ) (u l : E → ℝ) (v m : H → ℝ) (p : P → ℝ) :
  (u + B.mulVec (v + A.mulVec u) + G.mulVec p) ⬝ᵥ l + (v + A.mulVec u) ⬝ᵥ m =
    u ⬝ᵥ (l + A.transpose.mulVec (m + B.transpose.mulVec l)) + v ⬝ᵥ (m + B.transpose.mulVec l) +
      p ⬝ᵥ G.transpose.mulVec l
```

### `PhyslibElectromagnetism.Adjoint.response`

Along an arbitrary finite trajectory with a zero initial variation
and zero terminal costate, the total weighted electric observation
equals the material direction paired with all accumulated sensitivities.
The forward and adjoint recurrences are required only on the horizon.
The weight r at t observes the electric field *after* step t.

```lean
theorem PhyslibElectromagnetism.Adjoint.response {E H P : Type} [Fintype E] [Fintype H] [Fintype P] (N : ℕ)
  (A : ℕ → Matrix H E ℝ) (B : ℕ → Matrix E H ℝ) (G : ℕ → Matrix E P ℝ) (u l r : ℕ → E → ℝ)
  (v m : ℕ → H → ℝ) (p : P → ℝ) (hu : u 0 = 0) (hv : v 0 = 0) (hl : l N = 0) (hm : m N = 0)
  (mag : ∀ t < N, v (t + 1) = v t + (A t).mulVec (u t))
  (elec : ∀ t < N, u (t + 1) = u t + (B t).mulVec (v (t + 1)) + (G t).mulVec p)
  (backH : ∀ t < N, m t = m (t + 1) + (B t).transpose.mulVec (l (t + 1) + r t))
  (backE : ∀ t < N, l t = l (t + 1) + r t + (A t).transpose.mulVec (m t)) :
  ∑ t ∈ Finset.range N, u (t + 1) ⬝ᵥ r t =
    ∑ t ∈ Finset.range N, p ⬝ᵥ (G t).transpose.mulVec (l (t + 1) + r t)
```

Hypotheses:

- `hu : u 0 = 0`
- `hv : v 0 = 0`
- `hl : l N = 0`
- `hm : m N = 0`
- `mag : ∀ t < N, v (t + 1) = v t + (A t).mulVec (u t)`
- `elec : ∀ t < N, u (t + 1) = u t + (B t).mulVec (v (t + 1)) + (G t).mulVec p`
- `backH : ∀ t < N, m t = m (t + 1) + (B t).transpose.mulVec (l (t + 1) + r t)`
- `backE : ∀ t < N, l t = l (t + 1) + r t + (A t).transpose.mulVec (m t)`
