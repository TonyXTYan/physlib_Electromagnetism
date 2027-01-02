# Local and history terms of electromagnetic reaction

Module `PhyslibElectromagnetism.Curved.SelfForce`, source [`PhyslibElectromagnetism/Curved/SelfForce.lean`](../../../PhyslibElectromagnetism/Curved/SelfForce.lean).

Use c = G = 1, Gaussian charge q and signature (−,+,+,+). The
DeWitt–Brehme–Hobbs decomposition has a projected proper-time
derivative of the acceleration, a projected Ricci term and a
retarded history integral. The decomposition is a physical model
here. The calculations establish its mass-shell compatibility, flat
limit and the integral representation of the history contribution.
They do not construct a general retarded Green function.

We work with covectors. This lets us keep both indices of the
Ricci tensor and the field strength down, as in the action.

### `PhyslibElectromagnetism.Curved.SelfForce.project`

Spatial projection of a covector in the observer's proper frame.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.project (g : PhyslibElectromagnetism.Curved.Tensor)
  (u w : PhyslibElectromagnetism.Curved.Form) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def project (g : Tensor) (u w : Form) (i : Idx) :=
  w i + lower g u i * contract u w
```

### `PhyslibElectromagnetism.Curved.SelfForce.rate`

Covariant proper-time derivative of a differentiable vector along
a worldline with tangent u at the event x.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.rate (C : GeneralRelativity.CoordinateMetric)
  (x : SpaceTime) (u : PhyslibElectromagnetism.Curved.Form)
  (v : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def rate (C : CoordinateMetric 3) (x : SpaceTime 3) (u : Form)
    (v : ℝ → Form) (t : ℝ) (i : Idx) :=
  deriv (fun s => v s i) t +
    ∑ j, ∑ k, C.christoffel x i j k * u j * v t k
```

### `PhyslibElectromagnetism.Curved.SelfForce.acceleration`

Acceleration of a worldline from its proper-time velocity.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.acceleration (C : GeneralRelativity.CoordinateMetric)
  (y : ℝ → SpaceTime) (v : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def acceleration (C : CoordinateMetric 3) (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) :=
  rate C (y t) (v t) v t
```

### `PhyslibElectromagnetism.Curved.SelfForce.jerk`

Covariant jerk obtained by differentiating the acceleration.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.jerk (C : GeneralRelativity.CoordinateMetric)
  (y : ℝ → SpaceTime) (v : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def jerk (C : CoordinateMetric 3) (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) :=
  rate C (y t) (v t) (acceleration C y v) t
```

### `PhyslibElectromagnetism.Curved.SelfForce.localPart`

The projected local terms for proper-time velocity u and
contravariant jerk j. The curvature term carries the Hobbs coefficient.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.localPart (q : ℝ)
  (g Ric : PhyslibElectromagnetism.Curved.Tensor) (u j : PhyslibElectromagnetism.Curved.Form)
  (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def localPart (q : ℝ) (g Ric : Tensor) (u j : Form) (i : Idx) :=
  RadiationReaction.coefficient q * project g u (lower g j) i +
    q^2/3 * project g u (lower Ric u) i
```

### `PhyslibElectromagnetism.Curved.SelfForce.reaction`

Local terms plus the Lorentz force of the interior history field.
The worldline is parametrised by proper time with velocity v.

```lean
def PhyslibElectromagnetism.Curved.SelfForce.reaction (C : GeneralRelativity.CoordinateMetric) (q : ℝ)
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (y : ℝ → SpaceTime)
  (v : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ) (i : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def reaction (C : CoordinateMetric 3) (q : ℝ) (K : Kernel)
    (y : ℝ → SpaceTime 3) (v : ℝ → Form) (t : ℝ) (i : Idx) :=
  localPart q (C.gComp (y t)) (C.ricciComp (y t)) (v t) (jerk C y v t) i +
    tail q K t (y t) (v t) i
```

### `PhyslibElectromagnetism.Curved.SelfForce.lower_eq`

The same contraction represents both a lowered vector and a
bilinear form.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.lower_eq (g : PhyslibElectromagnetism.Curved.Tensor)
  (u v : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.contract u
      (PhyslibElectromagnetism.Curved.Charged.lower g v) =
    PhyslibElectromagnetism.Curved.Charged.pair g u v
```

### `PhyslibElectromagnetism.Curved.SelfForce.project_orthogonal`

The unit normalisation removes the temporal component.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.project_orthogonal
  {u : PhyslibElectromagnetism.Curved.Form} {g : PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Charged.pair g u u = -1)
  (w : PhyslibElectromagnetism.Curved.Form) :
  PhyslibElectromagnetism.Curved.Charged.contract u
      (PhyslibElectromagnetism.Curved.SelfForce.project g u w) =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Charged.pair g u u = -1`

### `PhyslibElectromagnetism.Curved.SelfForce.project_parallel`

Any covector parallel to the normal is annihilated.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.project_parallel {u : PhyslibElectromagnetism.Curved.Form}
  {g : PhyslibElectromagnetism.Curved.Tensor}
  (h : PhyslibElectromagnetism.Curved.Charged.pair g u u = -1)
  {w : PhyslibElectromagnetism.Curved.Form} (c : ℝ)
  (he :
    ∀ (i : PhyslibElectromagnetism.Curved.Idx),
      w i = c * PhyslibElectromagnetism.Curved.Charged.lower g u i) :
  PhyslibElectromagnetism.Curved.SelfForce.project g u w = 0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Charged.pair g u u = -1`
- `he : ∀ (i : PhyslibElectromagnetism.Curved.Idx), w i = c * PhyslibElectromagnetism.Curved.Charged.lower g u i`

### `PhyslibElectromagnetism.Curved.SelfForce.orthogonal`

Both the local and history contributions preserve the mass shell
for a normalised proper-time velocity.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.orthogonal (C : GeneralRelativity.CoordinateMetric) (q : ℝ)
  (K : PhyslibElectromagnetism.Curved.SelfForce.Kernel) (y : ℝ → SpaceTime)
  (v : ℝ → PhyslibElectromagnetism.Curved.Form) (t : ℝ)
  (h : PhyslibElectromagnetism.Curved.Charged.pair (C.gComp (y t)) (v t) (v t) = -1) :
  PhyslibElectromagnetism.Curved.Charged.contract (v t)
      (PhyslibElectromagnetism.Curved.SelfForce.reaction C q K y v t) =
    0
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Charged.pair (C.gComp (y t)) (v t) (v t) = -1`

### `PhyslibElectromagnetism.Curved.SelfForce.minkowski`

In an inertial Minkowski chart the local terms reduce exactly to
the lowered Lorentz–Abraham–Dirac force. The jerk contraction follows
by differentiating the unit-velocity relation in RadiationReaction.

```lean
theorem PhyslibElectromagnetism.Curved.SelfForce.minkowski (q : ℝ)
  {v a : ℝ → PhyslibElectromagnetism.Curved.Form} {t : ℝ} {j : PhyslibElectromagnetism.Curved.Form}
  (h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt v a t)
  (hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t) :
  PhyslibElectromagnetism.Curved.SelfForce.localPart q PhyslibElectromagnetism.Curved.Fluid.eta 0
      (v t) j =
    PhyslibElectromagnetism.Curved.Charged.lower PhyslibElectromagnetism.Curved.Fluid.eta
      (PhyslibElectromagnetism.Curved.RadiationReaction.reaction q (v t) (a t) j)
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.RadiationReaction.ProperAt v a t`
- `hj : ∀ (i : PhyslibElectromagnetism.Curved.Idx), HasDerivAt (fun s => a s i) (j i) t`
