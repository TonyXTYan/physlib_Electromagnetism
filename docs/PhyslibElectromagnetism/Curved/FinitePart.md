# Finite part of a retarded world-tube flux

Module `PhyslibElectromagnetism.Curved.FinitePart`, source [`PhyslibElectromagnetism/Curved/FinitePart.lean`](../../../PhyslibElectromagnetism/Curved/FinitePart.lean).

Flat spacetime, Gaussian units, c = 1 and signature (−,+,+,+). Cut the
constant-retarded-distance tube of radius R with two future light cones
emitted at proper times t+RL and t+RU, with fixed dimensionless L < U.
Average the outward side flux over this proper-time interval, reverse its
sign for recoil, and add the Coulomb mass times the acceleration at t.
This is a particular subtraction and correlated shrinking prescription.
The two end caps are not included in the side flux.

The finite result depends on the midpoint displacement. We compute that
dependence before imposing orthogonality. The admissible midpoint will
allow both cuts to lie in the past of t, for example L = −2 and U = −2/3.

### `PhyslibElectromagnetism.Curved.RadiationReaction.subtracted`

Recoil from side flux with a Coulomb mass subtraction. The denominator
is the proper-time separation of the cuts t+RL and t+RU. Use R > 0 and L < U.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.subtracted (q L U : ℝ)
  (u a : ℝ → PhyslibElectromagnetism.Curved.Form) (t R : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def subtracted (q L U : ℝ) (u a : ℝ → Form) (t R : ℝ) (i : Idx) :=
  coulombMass q R * a t i -
    (∫ l in (t+R*L)..(t+R*U), tubeFlux q R (u l) (a l) i) / (R*(U-L))
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce`

The candidate finite part with its dependence on the cut placement.
Here j is the proper-time derivative of a.

```lean
def PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce (q L U : ℝ)
  (v b j : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def finiteForce (q L U : ℝ) (v b j : Form) (i : Idx) :=
  -(q^2/2) * ((L+U)/2) * j i - power q b * v i
```

### `PhyslibElectromagnetism.Curved.RadiationReaction.finite_part`

Limit of the mass-subtracted recoil as the tube radius tends to zero.
We require proper time and continuous acceleration near t, and the derivative
of acceleration at t. No bound momentum or self-force law is assumed.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.finite_part {L U t : ℝ}
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form} (q : ℝ)
  (hLU : L < U) (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hc :
    ∀ᶠ (s : ℝ) in nhds t,
      ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.RadiationReaction.subtracted q L U u a t)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce q L U (u t) (a t) j))
```

Hypotheses:

- `hLU : L < U`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hc : ∀ᶠ (s : ℝ) in nhds t, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.coulomb_diverges`

The Coulomb energy removed by the prescription diverges for every
nonzero charge.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.coulomb_diverges {q : ℝ} (hq : q ≠ 0) :
  Filter.Tendsto (PhyslibElectromagnetism.Curved.RadiationReaction.coulombMass q)
    (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
```

Hypotheses:

- `hq : q ≠ 0`

### `PhyslibElectromagnetism.Curved.RadiationReaction.finite_projection`

The finite recoil contains a component parallel to the velocity
unless the midpoint displacement cancels the radiated power.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.finite_projection {t : ℝ}
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form}
  (q L U : ℝ) (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink (u t)
      (PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce q L U (u t) (a t) j) =
    q ^ 2 * PhyslibElectromagnetism.Curved.RadiationReaction.mink (a t) (a t) *
      ((L + U) / 4 + 2 / 3)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.orthogonal_iff`

At an accelerating event with nonzero charge, mass-shell compatibility
is equivalent to the indicated offset of the two cuts. This fixes their
midpoint, while leaving their separation arbitrary.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.orthogonal_iff {L U t : ℝ}
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form} {q : ℝ}
  (hq : q ≠ 0) (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) (ha : a t ≠ 0)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.RadiationReaction.mink (u t)
        (PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce q L U (u t) (a t) j) =
      0 ↔
    L + U = -(8 / 3)
```

Hypotheses:

- `hq : q ≠ 0`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `ha : a t ≠ 0`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.finite_reaction`

The compatible cut placement gives the Lorentz–Abraham–Dirac force,
including when the acceleration vanishes.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.finite_reaction {L U : ℝ} (hcut : L + U = -(8 / 3))
  (q : ℝ) (v b j : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.RadiationReaction.finiteForce q L U v b j =
    PhyslibElectromagnetism.Curved.RadiationReaction.reaction q v b j
```

Hypotheses:

- `hcut : L + U = -(8 / 3)`

### `PhyslibElectromagnetism.Curved.RadiationReaction.past_cuts`

The two cuts can both be strictly to the past of t. For instance
the interval [t−2R, t−2R/3] gives all components of the local reaction.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.past_cuts {t : ℝ}
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form} (q : ℝ)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t)
  (hc :
    ∀ᶠ (s : ℝ) in nhds t,
      ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  Filter.Tendsto
    (PhyslibElectromagnetism.Curved.RadiationReaction.subtracted q (-2) (-(2 / 3)) u a t)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibElectromagnetism.Curved.RadiationReaction.reaction q (u t) (a t) j))
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `hc : ∀ᶠ (s : ℝ) in nhds t, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`

### `PhyslibElectromagnetism.Curved.RadiationReaction.motion_iff`

A finite equation of motion in terms of the actual shrinking-tube
limit. At a charged accelerating event it is equivalent to the compatible
midpoint and local dressed momentum balance. Thus the forward direction
does not assume a form or coefficient for the bound four-momentum.

```lean
theorem PhyslibElectromagnetism.Curved.RadiationReaction.motion_iff {L U t : ℝ}
  {u a : ℝ → PhyslibElectromagnetism.Curved.Form} {j : PhyslibElectromagnetism.Curved.Form}
  {q m : ℝ} {F : PhyslibElectromagnetism.Curved.Tensor} (hLU : L < U) (hq : q ≠ 0)
  (hs : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), F i k = -F k i)
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t) (ha : a t ≠ 0)
  (hc :
    ∀ᶠ (s : ℝ) in nhds t,
      ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  Filter.Tendsto
      (fun R i =>
        PhyslibElectromagnetism.Curved.RadiationReaction.external q F (u t) i +
          PhyslibElectromagnetism.Curved.RadiationReaction.subtracted q L U u a t R i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i => m * a t i) ↔
    L + U = -(8 / 3) ∧
      PhyslibElectromagnetism.Curved.RadiationReaction.Balance m q
        (PhyslibElectromagnetism.Curved.RadiationReaction.coefficient q) F u a t
```

Hypotheses:

- `hLU : L < U`
- `hq : q ≠ 0`
- `hs : ∀ (i k : PhyslibElectromagnetism.Curved.Idx), F i k = -F k i`
- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt u a t`
- `ha : a t ≠ 0`
- `hc : ∀ᶠ (s : ℝ) in nhds t, ∀ (i : PhyslibElectromagnetism.Curved.Idx), ContinuousAt (fun l => a l i) s`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`
