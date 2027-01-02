# Complete associated Legendre basis in L²(dx)

Module `PhyslibElectromagnetism.Curved.PolarBasis`, source [`PhyslibElectromagnetism/Curved/PolarBasis.lean`](../../../PhyslibElectromagnetism/Curved/PolarBasis.lean).

To show totality multiply a possible orthogonal remainder by the
polar weight. Polynomial approximation annihilates the result against
all continuous tests. The only possible zeros of the multiplier are
the measure-zero poles. No endpoint regularity of the L² input is
required.

### `PhyslibElectromagnetism.Curved.Angular.raw_total`

A polar datum orthogonal to all associated Legendre functions of
a fixed order is zero almost everywhere.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.raw_total (k : ℕ)
  (f : ↥PhyslibElectromagnetism.Curved.Angular.Polar)
  (h : ∀ (n : ℕ), inner ℂ f (PhyslibElectromagnetism.Curved.Angular.raw k n) = 0) : f = 0
```

Hypotheses:

- `h : ∀ (n : ℕ), inner ℂ f (PhyslibElectromagnetism.Curved.Angular.raw k n) = 0`

### `PhyslibElectromagnetism.Curved.Angular.polar_complete`

The orthogonal complement of the span of the polar modes is trivial.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polar_complete (k : ℕ) :
  (Submodule.span ℂ (Set.range (PhyslibElectromagnetism.Curved.Angular.unitPolar k)))ᗮ = ⊥
```

### `PhyslibElectromagnetism.Curved.Angular.polarBasis`

Hilbert basis at order k. Its nth vector has degree k+n.

```lean
def PhyslibElectromagnetism.Curved.Angular.polarBasis (k : ℕ) :
  HilbertBasis ℕ ℂ ↥PhyslibElectromagnetism.Curved.Angular.Polar
```

Definition:

```lean
def polarBasis (k : ℕ) : HilbertBasis ℕ ℂ Polar :=
  HilbertBasis.mkOfOrthogonalEqBot (unitPolar_orthonormal k) (polar_complete k)
```

### `PhyslibElectromagnetism.Curved.Angular.polarBasis_apply`

The Hilbert basis uses the explicit normalised associated
Legendre functions, with no arbitrary basis completion.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polarBasis_apply (k n : ℕ) :
  (PhyslibElectromagnetism.Curved.Angular.polarBasis k) n =
    PhyslibElectromagnetism.Curved.Angular.unitPolar k n
```

### `PhyslibElectromagnetism.Curved.Angular.polar_parseval`

Parseval's identity on the full polar interval.

```lean
theorem PhyslibElectromagnetism.Curved.Angular.polar_parseval (k : ℕ)
  (f : ↥PhyslibElectromagnetism.Curved.Angular.Polar) :
  HasSum (fun n => ‖inner ℂ (PhyslibElectromagnetism.Curved.Angular.unitPolar k n) f‖ ^ 2) (‖f‖ ^ 2)
```
