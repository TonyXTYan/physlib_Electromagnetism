# Two signed copies of advanced Kerr–Newman

Module `PhyslibElectromagnetism.Curved.SignedCharts`, source [`PhyslibElectromagnetism/Curved/SignedCharts.lean`](../../../PhyslibElectromagnetism/Curved/SignedCharts.lean).

On each half V ≠ 0 the transition and inverse use ordinary real
logarithms and exponentials. Both copies meet the new V = 0 branch.
These inverses also give transition maps between inner and outer
bifurcation charts via the same advanced coordinates.

### `PhyslibElectromagnetism.Curved.Kruskal.signedExp`

Exponential with a choice of sign.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.signedExp (b : Bool) (s : ℝ) : ℝ
```

Definition:

```lean
def signedExp (b : Bool) (s : ℝ) := if b then Real.exp s else -Real.exp s
```

### `PhyslibElectromagnetism.Curved.Kruskal.side`

Sign of the advanced half of the chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.side (x : SpaceTime) : Bool
```

Definition:

```lean
def side (x : SpaceTime 3) : Bool := decide (0 < x V₀)
```

### `PhyslibElectromagnetism.Curved.Kruskal.log_signedExp`

The logarithm recovers the parameter on either copy.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.log_signedExp (b : Bool) (s : ℝ) :
  Real.log (PhyslibElectromagnetism.Curved.Kruskal.signedExp b s) = s
```

### `PhyslibElectromagnetism.Curved.Kruskal.signed_ne`

Neither exponential can reach V = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.signed_ne (b : Bool) (s : ℝ) :
  PhyslibElectromagnetism.Curved.Kruskal.signedExp b s ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.signed_log`

Nonzero V is recovered using its sign.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.signed_log {x : SpaceTime} (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.signedExp (PhyslibElectromagnetism.Curved.Kruskal.side x)
      (Real.log (x.val 3 (Sum.inl 0))) =
    x.val 3 (Sum.inl 0)
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.advanced`

Recover advanced coordinates from a half of a bifurcation chart.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.advanced (M a h : ℝ) (x : SpaceTime) : SpaceTime
```

Definition:

```lean
def advanced (M a h : ℝ) (x : SpaceTime 3) : SpaceTime 3 :=
  ⟨fun i => if i = V₀ then (h^2+a^2)/(h-M)*Real.log (x V₀)
    else if i = U₁ then radius h x else if i = Z₂ then x Z₂
    else x P₃ + a/(h-M)*Real.log (x V₀)⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.embed`

Embed an advanced chart in the chosen signed half of the extension.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.embed (M a h : ℝ) (b : Bool) (y : SpaceTime) : SpaceTime
```

Definition:

```lean
def embed (M a h : ℝ) (b : Bool) (y : SpaceTime 3) : SpaceTime 3 :=
  let V := signedExp b ((h-M)/(h^2+a^2)*y V₀)
  ⟨fun i => if i = V₀ then V else if i = U₁ then (y U₁-h)/V else if i = Z₂ then y Z₂
    else y P₃ - a/(h^2+a^2)*y V₀⟩
```

### `PhyslibElectromagnetism.Curved.Kruskal.side_embed`

The two embeddings have disjoint images.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.side_embed (M a h : ℝ) (b : Bool) (y : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.side
      (PhyslibElectromagnetism.Curved.Kruskal.embed M a h b y) =
    b
```

### `PhyslibElectromagnetism.Curved.Kruskal.embed_ne`

Neither image meets the omitted branch of the advanced system.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.embed_ne (M a h : ℝ) (b : Bool) (y : SpaceTime) :
  (PhyslibElectromagnetism.Curved.Kruskal.embed M a h b y).val 3 (Sum.inl 0) ≠ 0
```

### `PhyslibElectromagnetism.Curved.Kruskal.radius_embed`

Embedding preserves the physical radius.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.radius_embed (M a h : ℝ) (b : Bool) (y : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.radius h
      (PhyslibElectromagnetism.Curved.Kruskal.embed M a h b y) =
    y.val 3 (Sum.inr 0)
```

### `PhyslibElectromagnetism.Curved.Kruskal.regular_advanced`

The advanced domain condition is exactly the regularity of the new
radial and polar coordinates.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.regular_advanced {a h : ℝ} {x : SpaceTime} (M : ℝ)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) :
  PhyslibElectromagnetism.Curved.Ingoing.regular a
    (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x)
```

Hypotheses:

- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`

### `PhyslibElectromagnetism.Curved.Kruskal.advanced_embed`

Composition on the entire advanced chart, also on the horizons.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.advanced_embed {M a Q h : ℝ}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (b : Bool) (y : SpaceTime) :
  PhyslibElectromagnetism.Curved.Kruskal.advanced M a h
      (PhyslibElectromagnetism.Curved.Kruskal.embed M a h b y) =
    y
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`

### `PhyslibElectromagnetism.Curved.Kruskal.embed_advanced`

Composition on either V half, with the sign determined by the point.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.embed_advanced {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h) (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  PhyslibElectromagnetism.Curved.Kruskal.embed M a h (PhyslibElectromagnetism.Curved.Kruskal.side x)
      (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h x) =
    x
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.log_analytic`

On each half the logarithm in the real convention is analytic.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.log_analytic {x : SpaceTime} (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  AnalyticAt ℝ (fun z => Real.log (z.val 3 (Sum.inl 0))) x
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.analytic_advanced`

Forward transition functions are real analytic wherever V ≠ 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.analytic_advanced {x : SpaceTime} (M a h : ℝ)
  (hv : x.val 3 (Sum.inl 0) ≠ 0) (i : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun z => (PhyslibElectromagnetism.Curved.Kruskal.advanced M a h z).val 3 i) x
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`

### `PhyslibElectromagnetism.Curved.Kruskal.analytic_embed`

Inverse transitions are analytic for every finite advanced time.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.analytic_embed (M a h : ℝ) (b : Bool) (y : SpaceTime)
  (i : PhyslibElectromagnetism.Curved.Idx) :
  AnalyticAt ℝ (fun z => (PhyslibElectromagnetism.Curved.Kruskal.embed M a h b z).val 3 i) y
```

### `PhyslibElectromagnetism.Curved.Kruskal.continuous_coords`

Assemble componentwise continuity into a spacetime-valued map.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.continuous_coords.{u_1} {E : Type u_1} [TopologicalSpace E]
  {f : E → SpaceTime} {p : E}
  (hf : ∀ (i : Fin 1 ⊕ Fin 3), ContinuousAt (fun y => (f y).val 3 i) p) : ContinuousAt f p
```

Hypotheses:

- `hf : ∀ (i : Fin 1 ⊕ Fin 3), ContinuousAt (fun y => (f y).val 3 i) p`

### `PhyslibElectromagnetism.Curved.Kruskal.side_near`

Signed advanced time never needs a sign choice on one open half.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.side_near {x : SpaceTime} (hv : x.val 3 (Sum.inl 0) ≠ 0) :
  ∀ᶠ (z : SpaceTime) in nhds x,
    PhyslibElectromagnetism.Curved.Kruskal.side z = PhyslibElectromagnetism.Curved.Kruskal.side x
```

Hypotheses:

- `hv : x.val 3 (Sum.inl 0) ≠ 0`
