# Maxwell and dual profiles in a simple horizon chart

Module `PhyslibElectromagnetism.Curved.HorizonHodge`, source [`PhyslibElectromagnetism/Curved/HorizonHodge.lean`](../../../PhyslibElectromagnetism/Curved/HorizonHodge.lean).

Use orientation (V,U,u,φ). The signed Jacobian is (h²+a²)/(h−M).
For either choice of horizon the dual field has the same two-profile
form with (electric, magnetic) replaced by (magnetic, −electric).
We verify this directly by lowering both indices of the complementary
density. This avoids all coordinate denominators in U and V.

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.skew`

The six independent slots of a skew tensor in coordinate order.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.skew (b c d e f g : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def skew (b c d e f g : ℝ) (i j : Idx) : ℝ :=
  let A := fun i j : Idx =>
    if i = V₀ then if j = U₁ then b else if j = Z₂ then c else if j = P₃ then d else 0
    else if i = U₁ then if j = Z₂ then e else if j = P₃ then f else 0
    else if i = Z₂ ∧ j = P₃ then g else 0
  A i j - A j i
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.star`

Complementary coefficients in the chosen orientation.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.star (b c d e f g : ℝ) :
  PhyslibElectromagnetism.Curved.complement
      (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.skew b c d e f g) =
    PhyslibElectromagnetism.Curved.Kruskal.HorizonField.skew g (-f) e d (-c) b
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.shape`

Bivector coefficients for a general pair of principal profiles.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.shape (d a S B L Y U V f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def shape (d a S B L Y U V f b : ℝ) :=
  skew (-((S-U*V*L)/d)*f) (a*L/d*U*b) (-a*Y*U*f) 0 (-a*Y*V*f) (-B*b)
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form`

Written with the physical radius and latitude.

```lean
def PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form (M a h : ℝ) (x : SpaceTime) (f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) : ℝ
```

Definition:

```lean
def form (M a h : ℝ) (x : SpaceTime 3) (f b : ℝ) :=
  let r := radius h x
  shape (h-M) a (scale a h x) (r^2+a^2) (r+h) (1-x Z₂^2) (x U₁) (x V₀) f b
```

### `PhyslibElectromagnetism.Curved.Kruskal.HorizonField.lower`

The physical field is recovered by lowering the signed dual
density. This identity includes V = U = 0.

```lean
theorem PhyslibElectromagnetism.Curved.Kruskal.HorizonField.lower {M a Q h : ℝ} {x : SpaceTime}
  (H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h)
  (hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x) (f b : ℝ)
  (i j : PhyslibElectromagnetism.Curved.Idx) :
  PhyslibElectromagnetism.Curved.raise (PhyslibElectromagnetism.Curved.Kruskal.bridge M a h x)
      (PhyslibElectromagnetism.Curved.complement
        (PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x b (-f)))
      i j =
    (h ^ 2 + a ^ 2) / (h - M) * PhyslibElectromagnetism.Curved.Kruskal.scale a h x *
      PhyslibElectromagnetism.Curved.Kruskal.HorizonField.form M a h x f b i j
```

Hypotheses:

- `H : PhyslibElectromagnetism.Curved.Kruskal.Simple M a Q h`
- `hx : PhyslibElectromagnetism.Curved.Kruskal.valid a h x`
