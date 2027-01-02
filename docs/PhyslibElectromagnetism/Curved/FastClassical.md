# Classical data on a time strip

Module `PhyslibElectromagnetism.Curved.FastClassical`, source [`PhyslibElectromagnetism/Curved/FastClassical.lean`](../../../PhyslibElectromagnetism/Curved/FastClassical.lean).

Package continuous first derivatives for energy estimates. The time
set specifies the slices of interest, with two-sided derivatives at
every point. For simple waves this regularity is inherited from the
initial invariant via the characteristic Jacobian.

### `PhyslibElectromagnetism.Curved.Fast.OnStrip`

Continuity on a time strip, including arbitrary spatial positions.

```lean
def PhyslibElectromagnetism.Curved.Fast.OnStrip (I : Set ℝ)
  (f : PhyslibElectromagnetism.Curved.Fast.Profile) : Prop
```

Definition:

```lean
def OnStrip (I : Set ℝ) (f : Profile) :=
  ∀ t ∈ I, ∀ x, ContinuousAt (Function.uncurry f) (t,x)
```

### `PhyslibElectromagnetism.Curved.Fast.C1`

Scalar field with continuous first derivatives and the curve rule.

```lean
structure PhyslibElectromagnetism.Curved.Fast.C1 (I : Set ℝ) : Type
```

Definition:

```lean
structure C1 (I : Set ℝ) where
  val : Profile
  dt : Profile
  dx : Profile
  cont : OnStrip I val
  time : OnStrip I dt
  space : OnStrip I dx
  jet : ∀ t ∈ I, ∀ x, Jet val t x (dt t x) (dx t x)
```

### `PhyslibElectromagnetism.Curved.Fast.rate`

Differential of one characteristic speed in invariant variables.

```lean
def PhyslibElectromagnetism.Curved.Fast.rate (R S a b : ℝ) : ℝ
```

Definition:

```lean
def rate (R S a b : ℝ) := (3 * a + b) / (4 * cosh ((3*R+S)/4)^2)
```

### `PhyslibElectromagnetism.Curved.Fast.C1.add`

Sum of two scalar fields.

```lean
def PhyslibElectromagnetism.Curved.Fast.C1.add {I : Set ℝ}
  (f g : PhyslibElectromagnetism.Curved.Fast.C1 I) : PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def add (f g : C1 I) : C1 I where
  val t x := f.val t x + g.val t x
  dt t x := f.dt t x + g.dt t x
  dx t x := f.dx t x + g.dx t x
  cont t ht x := (f.cont t ht x).add (g.cont t ht x)
  time t ht x := (f.time t ht x).add (g.time t ht x)
  space t ht x := (f.space t ht x).add (g.space t ht x)
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_add (g.jet t ht x hu hv du dv) using 1
    ring
```

### `PhyslibElectromagnetism.Curved.Fast.C1.sub`

Difference of two scalar fields.

```lean
def PhyslibElectromagnetism.Curved.Fast.C1.sub {I : Set ℝ}
  (f g : PhyslibElectromagnetism.Curved.Fast.C1 I) : PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def sub (f g : C1 I) : C1 I where
  val t x := f.val t x - g.val t x
  dt t x := f.dt t x - g.dt t x
  dx t x := f.dx t x - g.dx t x
  cont t ht x := (f.cont t ht x).sub (g.cont t ht x)
  time t ht x := (f.time t ht x).sub (g.time t ht x)
  space t ht x := (f.space t ht x).sub (g.space t ht x)
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_sub (g.jet t ht x hu hv du dv) using 1
    ring
```

### `PhyslibElectromagnetism.Curved.Fast.C1.mul`

Product with continuous first derivatives.

```lean
def PhyslibElectromagnetism.Curved.Fast.C1.mul {I : Set ℝ}
  (f g : PhyslibElectromagnetism.Curved.Fast.C1 I) : PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def mul (f g : C1 I) : C1 I where
  val t x := f.val t x * g.val t x
  dt t x := f.dt t x * g.val t x + f.val t x * g.dt t x
  dx t x := f.dx t x * g.val t x + f.val t x * g.dx t x
  cont t ht x := (f.cont t ht x).mul (g.cont t ht x)
  time t ht x := ((f.time t ht x).mul (g.cont t ht x)).add
    ((f.cont t ht x).mul (g.time t ht x))
  space t ht x := ((f.space t ht x).mul (g.cont t ht x)).add
    ((f.cont t ht x).mul (g.space t ht x))
  jet t ht x := by
    intro u v s i j hu hv du dv
    convert (f.jet t ht x hu hv du dv).fun_mul (g.jet t ht x hu hv du dv) using 1
    rw [hu, hv]
    ring
```

### `PhyslibElectromagnetism.Curved.Fast.C1.continuous_rate`

The derivative rule for the speed preserves continuity.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.C1.continuous_rate {I : Set ℝ}
  {p q a b : PhyslibElectromagnetism.Curved.Fast.Profile}
  (hp : PhyslibElectromagnetism.Curved.Fast.OnStrip I p)
  (hq : PhyslibElectromagnetism.Curved.Fast.OnStrip I q)
  (ha : PhyslibElectromagnetism.Curved.Fast.OnStrip I a)
  (hb : PhyslibElectromagnetism.Curved.Fast.OnStrip I b) :
  PhyslibElectromagnetism.Curved.Fast.OnStrip I fun t x =>
    PhyslibElectromagnetism.Curved.Fast.rate (p t x) (q t x) (a t x) (b t x)
```

Hypotheses:

- `hp : PhyslibElectromagnetism.Curved.Fast.OnStrip I p`
- `hq : PhyslibElectromagnetism.Curved.Fast.OnStrip I q`
- `ha : PhyslibElectromagnetism.Curved.Fast.OnStrip I a`
- `hb : PhyslibElectromagnetism.Curved.Fast.OnStrip I b`

### `PhyslibElectromagnetism.Curved.Fast.C1.velocity`

Characteristic speed as a differentiable scalar field.

```lean
def PhyslibElectromagnetism.Curved.Fast.C1.velocity {I : Set ℝ}
  (f g : PhyslibElectromagnetism.Curved.Fast.C1 I) : PhyslibElectromagnetism.Curved.Fast.C1 I
```

Definition:

```lean
def velocity (f g : C1 I) : C1 I where
  val t x := speed (f.val t x) (g.val t x)
  dt t x := rate (f.val t x) (g.val t x) (f.dt t x) (g.dt t x)
  dx t x := rate (f.val t x) (g.val t x) (f.dx t x) (g.dx t x)
  cont t ht x := (tanh_rate _).continuousAt.comp
    ((((f.cont t ht x).const_mul 3).add (g.cont t ht x)).div_const 4)
  time := continuous_rate f.cont g.cont f.time g.time
  space := continuous_rate f.cont g.cont f.space g.space
  jet t ht x := by
    intro u v s i j hu hv du dv
    have h := (((f.jet t ht x hu hv du dv).const_mul 3).fun_add
      (g.jet t ht x hu hv du dv)).div_const 4
    convert (tanh_rate _).comp s h using 1
    · rfl
    rw [hu, hv]
    unfold rate
    ring
```

### `PhyslibElectromagnetism.Curved.Fast.Classical`

Classical transverse solution in Riemann variables, requiring the
physical current equations at each event.

```lean
structure PhyslibElectromagnetism.Curved.Fast.Classical (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (I : Set ℝ) : Type
```

Definition:

```lean
structure Classical (L : Law) (I : Set ℝ) where
  R : C1 I
  S : C1 I
  ordered : ∀ t x, S.val t x < R.val t x
  physical : ∀ t ∈ I, ∀ x, Solves L (reconstruct R.val S.val ordered) t x
```

### `PhyslibElectromagnetism.Curved.Fast.Classical.system`

Diagonal equations for any classical solution follow directly from
the physical currents, without a simple-wave hypothesis.

```lean
theorem PhyslibElectromagnetism.Curved.Fast.Classical.system {I : Set ℝ}
  {L : PhyslibElectromagnetism.Curved.Fast.Law} {t : ℝ}
  (F : PhyslibElectromagnetism.Curved.Fast.Classical L I) (ht : t ∈ I) (x : ℝ) :
  F.R.dt t x + PhyslibElectromagnetism.Curved.Fast.speed (F.R.val t x) (F.S.val t x) * F.R.dx t x =
      0 ∧
    F.S.dt t x +
        PhyslibElectromagnetism.Curved.Fast.speed (F.S.val t x) (F.R.val t x) * F.S.dx t x =
      0
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibElectromagnetism.Curved.Fast.Data.classical`

For continuously differentiable initial data the simple wave is a
classical solution on any set of regular slices.

```lean
def PhyslibElectromagnetism.Curved.Fast.Data.classical {I : Set ℝ}
  (D : PhyslibElectromagnetism.Curved.Fast.Data) (L : PhyslibElectromagnetism.Curved.Fast.Law)
  (h : ContDiff ℝ 1 D.R)
  (reg : ∀ t ∈ I, ∃ «δ», PhyslibElectromagnetism.Curved.Fast.Regular D.V t «δ») :
  PhyslibElectromagnetism.Curved.Fast.Classical L I
```

Definition:

```lean
def Data.classical (D : Data) (L : Law) (h : ContDiff ℝ 1 D.R)
    (reg : ∀ t ∈ I, ∃ δ, Regular D.V t δ) : Classical L I := by
  have hw : OnStrip I D.wave := by
    intro t ht x
    obtain ⟨_, hr⟩ := reg t ht
    exact (D.diff _).continuousAt.comp (D.causal.cont hr x)
  have hv : ContDiff ℝ 1 D.V := by
    have he : D.V = fun r => sinh ((3 * D.R r + D.S)/4) / cosh ((3 * D.R r + D.S)/4) := by
      funext r
      exact tanh_eq_sinh_div_cosh _
    rw [he]
    have hh := ((((contDiff_const (c := (3:ℝ))).mul h).add (contDiff_const (c := D.S))).div_const 4)
    exact hh.sinh.div hh.cosh (fun _ => (cosh_pos _).ne')
  have hd : OnStrip I D.slope := by
    intro t ht x
    obtain ⟨_, hr⟩ := reg t ht
    have hf := D.causal.cont hr x
    exact ((h.continuous_deriv (by decide)).continuousAt.comp hf).div
      (continuousAt_const.add (continuousAt_fst.mul
        ((hv.continuous_deriv (by decide)).continuousAt.comp hf)))
      (hr.1.trans_le (hr.2 (foot D.V t x))).ne'
  let R : C1 I := ⟨D.wave, fun t x => -speed (D.wave t x) D.S * D.slope t x, D.slope, hw,
    fun t ht x => by
      obtain ⟨_, hr⟩ := reg t ht
      exact ((D.causal.diff _).continuousAt.comp (D.causal.cont hr x)).neg.mul (hd t ht x),
    hd, fun t ht x => (reg t ht).elim fun _ hr => D.wave_jet hr x⟩
  let S : C1 I := ⟨fun _ _ => D.S, fun _ _ => 0, fun _ _ => 0,
    fun _ _ _ => continuousAt_const, fun _ _ _ => continuousAt_const,
    fun _ _ _ => continuousAt_const, by
      intro t ht x u v s i j hu hv du dv
      simpa using hasDerivAt_const s D.S⟩
  refine ⟨R, S, D.order, fun t ht x => ?_⟩
  obtain ⟨_, hr⟩ := reg t ht
  exact D.solves L hr x
```
