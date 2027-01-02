# Bianchi I metric and its Levi-Civita connection

Module `PhyslibElectromagnetism.Curved.BianchiChart`, source [`PhyslibElectromagnetism/Curved/BianchiChart.lean`](../../../PhyslibElectromagnetism/Curved/BianchiChart.lean).

The spacetime coordinates are (t,x,y,z) in proper-time gauge. The first
two state variables are scale factors, and the next two are prescribed
to be their logarithmic derivatives. No Einstein equation or material
evolution is used to evaluate the connection.

### `PhyslibElectromagnetism.Curved.Bianchi.four`

Expand a spacetime contraction in the coordinate basis.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.four (q : PhyslibElectromagnetism.Curved.Idx → ℝ) :
  ∑ i, q i = q (Sum.inl 0) + (q (Sum.inr 0) + q (Sum.inr 1) + q (Sum.inr 2))
```

### `PhyslibElectromagnetism.Curved.Bianchi.diagonal`

Diagonal tensor with common x and y components.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.diagonal (u v w : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def diagonal (u v w : ℝ) (i j : Idx) :=
  if i = j then if i = T₀ then u else if i = Z₃ then w else v else 0
```

### `PhyslibElectromagnetism.Curved.Bianchi.metric`

Metric components with transverse scale A and axial scale D.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.metric (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def metric (x : State) := diagonal (-1) (x 0 ^ 2) (x 1 ^ 2)
```

### `PhyslibElectromagnetism.Curved.Bianchi.inverse`

Inverse metric in the same coordinate order.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.inverse (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def inverse (x : State) := diagonal (-1) (x 0 ^ 2)⁻¹ (x 1 ^ 2)⁻¹
```

### `PhyslibElectromagnetism.Curved.Bianchi.inverse_identity`

Invertibility follows from positive initial scale factors propagated
by the flow.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.inverse_identity
  {x : PhyslibElectromagnetism.Curved.Bianchi.State}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  ∑ k,
      PhyslibElectromagnetism.Curved.Bianchi.metric x i k *
        PhyslibElectromagnetism.Curved.Bianchi.inverse x k j =
    if i = j then 1 else 0
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical x`

### `PhyslibElectromagnetism.Curved.Bianchi.chart`

Axisymmetric Bianchi I in Physlib's chart interface.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.chart
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) : GeneralRelativity.CoordinateMetric
```

Definition:

```lean
def chart (f : ℝ → State) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (fun y => metric (f (y T₀))) (fun y => inverse (f (y T₀)))
    {y | Physical (f (y T₀))}
    (fun _ i j => by
      by_cases h : i = j
      · rw [h]
      · simp [metric, diagonal, h, Ne.symm h])
    (fun _ hx => inverse_identity hx)
```

### `PhyslibElectromagnetism.Curved.Bianchi.chart_g`

Components of the covariant metric.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.chart_g
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (z : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).gComp z i j =
    PhyslibElectromagnetism.Curved.Bianchi.metric (f (z.val 3 (Sum.inl 0))) i j
```

### `PhyslibElectromagnetism.Curved.Bianchi.chart_gi`

Components of the contravariant inverse.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.chart_gi
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (z : SpaceTime)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).ginvComp z i j =
    PhyslibElectromagnetism.Curved.Bianchi.inverse (f (z.val 3 (Sum.inl 0))) i j
```

### `PhyslibElectromagnetism.Curved.Bianchi.Kinematic`

The kinematic equations for the transverse and longitudinal
expansion rates. They fix the meaning of the two velocity variables.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.Kinematic
  (f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State) (t : ℝ) : Prop
```

Definition:

```lean
def Kinematic (f : ℝ → State) (t : ℝ) :=
  HasDerivAt (fun s => f s 0) (f t 2 * f t 0) t ∧
  HasDerivAt (fun s => f s 1) (f t 3 * f t 1) t
```

### `PhyslibElectromagnetism.Curved.Bianchi.Evolves.kinematic`

Evolution includes the kinematic equations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.Evolves.kinematic
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {t γ : ℝ}
  (h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t) :
  PhyslibElectromagnetism.Curved.Bianchi.Kinematic f t
```

Hypotheses:

- `h : PhyslibElectromagnetism.Curved.Bianchi.Evolves γ f t`

### `PhyslibElectromagnetism.Curved.Bianchi.table`

Angularly symmetric array for the only possibly nonzero connection
coefficients, with t the time index and i spatial.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.table (u v h k : ℝ)
  (l i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def table (u v h k : ℝ) (l i j : Idx) : ℝ :=
  if l = T₀ then diagonal 0 u v i j
  else if (i = T₀ ∧ j = l) ∨ (j = T₀ ∧ i = l) then if l = Z₃ then k else h
  else 0
```

### `PhyslibElectromagnetism.Curved.Bianchi.gamma`

Sparse coefficients Γᵗᵢᵢ and Γⁱₜᵢ.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.gamma (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (l i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gamma (x : State) := table (x 2 * x 0^2) (x 3 * x 1^2) (x 2) (x 3)
```

### `PhyslibElectromagnetism.Curved.Bianchi.metricRate`

Directional derivative of the chart metric along proper time.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.metricRate (x : PhyslibElectromagnetism.Curved.Bianchi.State)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def metricRate (x : State) := diagonal 0 (2 * x 2 * x 0^2) (2 * x 3 * x 1^2)
```

### `PhyslibElectromagnetism.Curved.Bianchi.christoffel`

The 64 Christoffel symbols of the metric follow from the two
kinematic equations at the time of the event.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.christoffel
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0)))
  (k i j : PhyslibElectromagnetism.Curved.Idx) :
  (PhyslibElectromagnetism.Curved.Bianchi.chart f).christoffel z k i j =
    PhyslibElectromagnetism.Curved.Bianchi.gamma (f (z.val 3 (Sum.inl 0))) k i j
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : PhyslibElectromagnetism.Curved.Bianchi.Kinematic f (z.val 3 (Sum.inl 0))`

### `PhyslibElectromagnetism.Curved.Bianchi.gammaRate`

Proper-time derivative of the connection for an arbitrary state
derivative v. Only its expansion-rate components enter this formula.

```lean
def PhyslibElectromagnetism.Curved.Bianchi.gammaRate
  (x v : PhyslibElectromagnetism.Curved.Bianchi.State)
  (l i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def gammaRate (x v : State) :=
  table ((v 2 + 2*x 2^2) * x 0^2) ((v 3 + 2*x 3^2) * x 1^2) (v 2) (v 3)
```

### `PhyslibElectromagnetism.Curved.Bianchi.christoffel_rate`

Derivative of a Christoffel symbol when kinematics holds on a
neighbourhood, without any assumption on the dynamical field equations.

```lean
theorem PhyslibElectromagnetism.Curved.Bianchi.christoffel_rate
  {f : ℝ → PhyslibElectromagnetism.Curved.Bianchi.State}
  {v : PhyslibElectromagnetism.Curved.Bianchi.State} {z : SpaceTime}
  (hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0))))
  (h :
    ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s)
  (dv : HasDerivAt f v (z.val 3 (Sum.inl 0))) (p l i j : PhyslibElectromagnetism.Curved.Idx) :
  SpaceTime.deriv p (fun y => (PhyslibElectromagnetism.Curved.Bianchi.chart f).christoffel y l i j)
      z =
    PhyslibElectromagnetism.Curved.Bianchi.gammaRate (f (z.val 3 (Sum.inl 0))) v l i j *
      if p = Sum.inl 0 then 1 else 0
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Bianchi.Physical (f (z.val 3 (Sum.inl 0)))`
- `h : ∀ᶠ (s : ℝ) in nhds (z.val 3 (Sum.inl 0)), PhyslibElectromagnetism.Curved.Bianchi.Kinematic f s`
- `dv : HasDerivAt f v (z.val 3 (Sum.inl 0))`
